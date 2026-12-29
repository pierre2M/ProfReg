import ProfReg.PR66_ReglesAmontDeLaTable
/-!
# PR-75 — La comptabilité publique locale : crédits, engagement, deux registres, neutralisation

Décisions n° 197 (CP-6, CP-7, CP-9), n° 200 (CP-3, CP-4) et correction n° 204 du set. Ensemble Ontologie : `mrc-pced.ttl` §36, §38 et §40,
`mrc-pced-shapes.ttl` §37 et §39. Sources : instruction M57 au 1er janvier 2026 ; décret n° 2012-1246, art. 11, 18, 30 ;
CGCT, art. L. 1612-29 et L. 1617-3.

**Ce que le fichier établit.**
· **Crédits (CP-3).** Le dépassement se calcule sur les seuls actes de l'ordonnateur ; un acte de plus ne le lève jamais ; une décision
  modificative égale au dépassement le lève ; un acte d'une autre nature, ou exécuté sans prévision, ne compte pas.
· **Engagement (CP-4).** La table admet aussi bien `E+ ↔ C+` que `e ↔ D+` : elle **ne tranche pas** CP-4, qui est une règle de date.
  Si la dette et la créance naissent toutes deux au droit acquis du tiers, l'écart entre les deux livres est nul à toute date. Si le
  débiteur attend le versement, il y a écart exactement entre les deux dates : c'est le cas de la subvention d'équipement en M57.
· **Deux registres (CP-6).** Le livre du comptable est compatible avec n'importe quel montant de restes à réaliser.
· **Neutralisation (CP-7).** Elle a le même couple de typages qu'une reprise, seul l'attribut déclaré les sépare ; neutraliser la dotation entière rend
  le résultat indépendant de l'usure.
· **Hors domaine (CP-9).** L'exception du mandat exige mandant et mandataire distincts, une convention et un livre tenu par l'un des deux.

**Ce qu'il n'établit pas.** La portée juridique des règles, la réalité d'une cession ou d'une convention déclarée, la fongibilité entre
articles, et les engagements longs, que CP-4 laisse hors du bilan. Les montants sont des entiers (centimes). `[LIMITE DÉCLARÉE]`
Seconde exception de CP-9 (`C+ ↔ E+` dans un seul livre, subvention titrée) : non modélisée, elle ne porte pas sur un couple hors domaine.
-/

namespace ProfRegPR75

open ProfRegPR29 SondePCEDed

/-! ## 1. Crédits votés (CP-3) -/

inductive NatureActe where
  | engagement | mandat
  deriving DecidableEq, Repr

structure Acte where
  nature        : NatureActe
  montant       : Int
  /-- L'acte cite une règle qui dispense de crédits ouverts (cession ; n° 204). -/
  sansPrevision : Bool
  deriving DecidableEq, Repr

structure Autorisation where
  plafond   : Int
  plafonne  : NatureActe → Bool

/-- Cumul des actes d'une nature qui consomment des crédits. -/
def cumul (n : NatureActe) : List Acte → Int
  | []     => 0
  | a :: l => (if a.nature = n ∧ a.sansPrevision = false then a.montant else 0) + cumul n l

/-- Le plafond après modifications (virements et décisions modificatives, de signe quelconque). -/
def plafondModifie (A : Autorisation) (dm : List Int) : Int := A.plafond + dm.foldr (· + ·) 0

/-- Dépassement pour une nature d'acte. **Aucun livre n'est un argument** : le verdict ne lit que l'autorisation et les actes. -/
def depasse (A : Autorisation) (dm : List Int) (n : NatureActe) (l : List Acte) : Bool :=
  A.plafonne n && decide (plafondModifie A dm < cumul n l)

/-- **Un acte de plus ne lève jamais un dépassement**, dès lors que son montant n'est pas négatif. -/
theorem un_acte_de_plus_ne_leve_pas_le_depassement (A : Autorisation) (dm : List Int) (n : NatureActe) (l : List Acte)
    (a : Acte) (h : 0 ≤ a.montant) (hd : depasse A dm n l = true) : depasse A dm n (a :: l) = true := by
  simp only [depasse, Bool.and_eq_true, decide_eq_true_eq, cumul] at hd ⊢
  refine ⟨hd.1, ?_⟩
  have := hd.2
  split <;> omega

/-- **Une modification égale au dépassement le lève.** -/
theorem la_decision_modificative_leve_le_depassement (A : Autorisation) (dm : List Int) (n : NatureActe) (l : List Acte) :
    depasse A ((cumul n l - plafondModifie A dm) :: dm) n l = false := by
  have h : plafondModifie A ((cumul n l - plafondModifie A dm) :: dm) = cumul n l := by
    simp only [plafondModifie, List.foldr_cons]; omega
  simp [depasse, h]

/-- **Un acte d'une autre nature ne compte pas** : un mandat ne consomme pas une autorisation de programme. -/
theorem une_autre_nature_ne_compte_pas (n : NatureActe) (l : List Acte) (a : Acte) (h : a.nature ≠ n) :
    cumul n (a :: l) = cumul n l := by
  simp [cumul, h]

/-- **Une cession exécutée sans prévision ne compte pas** (M57, tome 1, p. 142). -/
theorem sans_prevision_ne_compte_pas (n : NatureActe) (l : List Acte) (a : Acte) (h : a.sansPrevision = true) :
    cumul n (a :: l) = cumul n l := by
  simp [cumul, h]

/-- **Témoin discriminant, cas de Castelmaurou** (chapitre 040, exercice 2024, en centimes) : la même somme dépasse le plafond si la
    cession n'est pas déclarée, et ne le dépasse pas si elle l'est. -/
theorem credits_temoin_discriminant :
    depasse ⟨1500000, fun _ => true⟩ [] .mandat [⟨.mandat, 290900, false⟩, ⟨.mandat, 3003735, false⟩] = true
  ∧ depasse ⟨1500000, fun _ => true⟩ [] .mandat [⟨.mandat, 290900, false⟩, ⟨.mandat, 3003735, true⟩] = false := by
  decide

/-! ## 2. De l'engagement à la dette (CP-4) -/

/-- **La table ne tranche pas CP-4** : les deux écritures en concurrence sont admises. -/
theorem la_table_ne_tranche_pas_l_engagement :
    admisPaire2312 Prim.E⁺ [Prim.C⁺] = true ∧ admisPaire2312 Prim.e° [Prim.D⁺] = true := by
  decide

/-- Une obligation à deux livres : le droit du tiers est acquis à une date, le débiteur inscrit sa dette à une autre. -/
structure Obligation where
  montant       : Int
  droitAcquis   : Nat
  detteInscrite : Nat

/-- Créance du tiers moins dette du débiteur, à la date `t`. -/
def ecartMiroir (o : Obligation) (t : Nat) : Int :=
  (if o.droitAcquis ≤ t then o.montant else 0) - (if o.detteInscrite ≤ t then o.montant else 0)

/-- **Règle CP-4 : si la dette s'inscrit au droit acquis, l'écart est nul à toute date.** -/
theorem dette_au_droit_acquis_sans_ecart (m : Int) (d t : Nat) : ecartMiroir ⟨m, d, d⟩ t = 0 := by
  simp [ecartMiroir]

/-- **Subvention d'équipement en M57** : bénéficiaire à la notification, collectivité au versement. L'écart existe exactement entre
    les deux dates. -/
theorem dette_au_versement_ecart_entre_les_deux_dates (m : Int) (a v t : Nat) (hm : m ≠ 0) (hav : a ≤ v) :
    ecartMiroir ⟨m, a, v⟩ t ≠ 0 ↔ (a ≤ t ∧ t < v) := by
  unfold ecartMiroir
  rcases Nat.lt_or_ge t a with h1 | h1 <;> rcases Nat.lt_or_ge t v with h2 | h2
  · rw [if_neg (Nat.not_le.mpr h1), if_neg (Nat.not_le.mpr h2)]
    exact ⟨fun h => absurd (Int.sub_self 0) h, fun h => absurd h.1 (Nat.not_le.mpr h1)⟩
  · exact absurd (Nat.le_trans hav h2) (Nat.not_le.mpr h1)
  · rw [if_pos h1, if_neg (Nat.not_le.mpr h2), Int.sub_zero]
    exact ⟨fun _ => ⟨h1, h2⟩, fun _ => hm⟩
  · rw [if_pos h1, if_pos h2]
    exact ⟨fun h => absurd (Int.sub_self m) h, fun h => absurd h.2 (Nat.not_lt.mpr h2)⟩

/-! ## 3. Deux registres pour un titulaire (CP-6) -/

/-- Restes à réaliser : engagé et non mandaté. -/
def restesARealiser (l : List Acte) : Int := cumul .engagement l - cumul .mandat l

/-- Ce que le livre du comptable reçoit : les seuls mandats. -/
def vuParLeComptable (l : List Acte) : List Acte := l.filter (fun a => a.nature == .mandat)

/-- **Le livre du comptable ne dit rien des restes à réaliser** : pour tout registre et tout montant `r`, un autre registre a les mêmes
    mandats et `r` de restes. -/
theorem le_livre_du_comptable_ne_dit_pas_les_restes (l : List Acte) (r : Int) :
    ∃ l' : List Acte, vuParLeComptable l' = vuParLeComptable l ∧ restesARealiser l' = r := by
  refine ⟨⟨.engagement, r - restesARealiser l, false⟩ :: l, ?_, ?_⟩
  · simp [vuParLeComptable]
  · simp only [restesARealiser, cumul]; simp; omega

/-! ## 4. Neutralisation de l'amortissement (CP-7) -/

/-- Une écriture `E− ↔ d`, avec ce qui la distingue : neutralise-t-elle une dotation ? -/
structure RepriseOuNeutralisation where
  coteA     : Typage
  coteB     : Typage
  neutralise : Bool

def reprise : RepriseOuNeutralisation := ⟨Prim.E⁻, Prim.d°, false⟩
def neutralisation : RepriseOuNeutralisation := ⟨Prim.E⁻, Prim.d°, true⟩

/-- **Même couple, admis par la table dans les deux cas ; seul l'attribut déclaré les sépare** (témoin). -/
theorem le_couple_ne_separe_pas_la_neutralisation :
    reprise.coteA = neutralisation.coteA ∧ reprise.coteB = neutralisation.coteB
  ∧ admisPaire2312 Prim.E⁻ [Prim.d°] = true
  ∧ reprise.neutralise ≠ neutralisation.neutralise := by
  decide

/-- Résultat d'un exercice : autres produits nets, dotation aux amortissements, part neutralisée. -/
def resultat (autres dotation neutralisee : Int) : Int := autres - dotation + neutralisee

/-- **Neutraliser toute la dotation rend le résultat indépendant de l'usure.** -/
theorem la_neutralisation_entiere_efface_l_usure (r a a' : Int) : resultat r a a = resultat r a' a' := by
  simp only [resultat]; omega

/-- **Sans neutralisation, l'usure se lit dans le résultat** (témoin). -/
theorem sans_neutralisation_l_usure_se_lit : resultat 100 10 0 ≠ resultat 100 40 0 := by
  decide

/-! ## 5. Portée du hors domaine (CP-9) -/

/-- Un couple `C+ ↔ D+` ou `C− ↔ D−` et les agents de l'opération déclarée. -/
structure CoupleReciproque where
  memeLivre  : Bool
  titulaire  : Nat
  mandant    : Option Nat
  mandataire : Option Nat
  convention : Bool
  deriving DecidableEq, Repr

/-- L'opération pour compte de tiers est bien déclarée, et le livre est celui de l'une des deux parties. -/
def mandatDeclare (x : CoupleReciproque) : Bool :=
  match x.mandant, x.mandataire with
  | some m, some n => x.convention && m != n && (x.titulaire == m || x.titulaire == n)
  | _, _           => false

/-- Hors domaine : les deux côtés dans le même registre, sans mandat déclaré. -/
def horsDomaine (x : CoupleReciproque) : Bool := x.memeLivre && !mandatDeclare x

/-- **Entre deux livres, rien n'est hors domaine** : les miroirs de la n° 104 restent admis. -/
theorem entre_deux_livres_jamais_hors_domaine (t : Nat) (m n : Option Nat) (c : Bool) :
    horsDomaine ⟨false, t, m, n, c⟩ = false := by
  simp [horsDomaine]

/-- **Un mandat à soi-même n'ouvre pas l'exception.** -/
theorem un_mandat_a_soi_meme_reste_hors_domaine (t m : Nat) (c : Bool) :
    horsDomaine ⟨true, t, some m, some m, c⟩ = true := by
  simp [horsDomaine, mandatDeclare]

/-- **Témoin discriminant** : même couple, même livre ; la convention, puis le titulaire du livre, changent le verdict. -/
theorem hors_domaine_temoin_discriminant :
    horsDomaine ⟨true, 1, some 1, some 2, true⟩ = false
  ∧ horsDomaine ⟨true, 1, some 1, some 2, false⟩ = true
  ∧ horsDomaine ⟨true, 3, some 1, some 2, true⟩ = true := by
  decide

end ProfRegPR75
