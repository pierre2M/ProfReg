import ProfReg.Sonde_PCEDed
import ProfReg.PR26_ExtinctionSecondAxe
/-!
# PR-29 — La table §8.5.2 : lecture du « + », colonne dédoublée, arités

28 septembre 2026. Décision du porteur (groupe C de l'audit du 26/09, lot C-α) :
**(c) puis (a)** — le « + » de la ligne `D−` est déclaré **composite** (lecture
de §8.5.4), puis la colonne « Nature de la relation » est **dédoublée** en
*lieu de l'écriture* (un livre / deux livres / trois livres) et *contrepartie
nommée*. Les quatre vraies lacunes (`E+→C+`, `E+→D+`, `E−→C−`, `d→C−`) sont
traitées au cas par cas, comme toute lacune de table (arbitrage A8).
[En-tête corrigé le 29/09/2026 — M11 : il disait « deux lacunes » ; aligné sur
`sous_la_colonne_dedoublee_restent_quatre_lacunes`, décision du porteur du 28/09.]

**Deux natures dans ce fichier.**
· §1-§2 formalisent **un texte** — la table du 18/09 (`miroir1809`) et ses
  colonnes : ils se comptent dans la **colonne texte**, comme la sonde.
· §3-§4 portent sur l'architecture : le statut d'un couple absent (C-3) et la
  troisième arité (C-14).

`[RÉSERVE DE MODÈLE]` L'affectation d'un lieu à chaque branche est la lecture
de l'instructeur (Instruction groupe C, §1.2), **validée par le porteur le
28/09** ; les branches « cas par cas » (`D+ ↔ D−`, `D− ↔ D+`) n'ont pas de lieu
unique et restent déclarées cas par cas.
-/

namespace ProfRegPR29

open SondePCEDed

/-! ## 1. Les deux lectures du « + » -/

/-- Lecture littérale : la ligne `y` porte `x` **seul**. -/
def porteLitteral (y x : Typage) : Bool := decide ([x] ∈ miroir1809 y)

/-- Lecture composite (décision (c), 28/09) : le « + » d'un composite vaut pour
    chacune de ses composantes — `C− + e` porte `C−` et porte `e`. -/
def porteComposante (y x : Typage) : Bool :=
  (miroir1809 y).any (fun l => decide (x ∈ l))

/-! ## 2. Les colonnes -/

/-- Colonne d'origine « Nature de la relation » (B7, 18/09). -/
inductive Nature where
  | intra | inter | mixte | casParCas
  deriving DecidableEq, Repr

/-- Colonne dédoublée (décision (a), 28/09) : **lieu de l'écriture**. -/
inductive Lieu where
  | unLivre | deuxLivres | troisLivres
  deriving DecidableEq, Repr

structure Branche where
  a      : Typage
  b      : Typage
  nature : Nature
  /-- `none` : déclaré cas par cas. -/
  lieu   : Option Lieu
  /-- Une contrepartie est nommée (autre acteur), quel que soit le livre. -/
  contrepartieNommee : Bool
  deriving DecidableEq, Repr

/-- Les 27 branches à contrepartie simple de la table du 18/09 (`E+ ↔ ∅` exclue ;
    la ligne composite `P+ + D+ ↔ P− + D−` est hors de `miroir1809`). -/
def branches : List Branche :=
  [ ⟨Prim.P⁺, Prim.D⁺, .inter, some .unLivre, true⟩
  , ⟨Prim.P⁺, Prim.e°, .intra, some .unLivre, false⟩
  , ⟨Prim.P⁺, Prim.P⁻, .intra, some .unLivre, false⟩
  , ⟨Prim.P⁻, Prim.C⁺, .inter, some .unLivre, true⟩
  , ⟨Prim.P⁻, Prim.d°, .intra, some .unLivre, false⟩
  , ⟨Prim.P⁻, Prim.P⁺, .intra, some .unLivre, false⟩
  , ⟨Prim.P⁻, Prim.e°, .intra, some .unLivre, false⟩
  , ⟨Prim.C⁺, Prim.D⁺, .inter, some .deuxLivres, true⟩
  , ⟨Prim.C⁻, Prim.D⁻, .inter, some .deuxLivres, true⟩
  , ⟨Prim.E⁺, Prim.D⁺, .inter, some .deuxLivres, true⟩   -- « chez B » (corrigé le 28/09)
  , ⟨Prim.E⁺, Prim.C⁺, .inter, some .deuxLivres, true⟩   -- « chez B » (corrigé le 28/09)
  , ⟨Prim.E⁺, Prim.e°, .intra, some .unLivre, false⟩
  , ⟨Prim.E⁺, Prim.E⁻, .intra, some .unLivre, false⟩
  , ⟨Prim.E⁺, Prim.D⁻, .mixte, some .unLivre, true⟩
  , ⟨Prim.E⁻, Prim.C⁻, .inter, some .deuxLivres, true⟩
  , ⟨Prim.E⁻, Prim.D⁺, .inter, some .unLivre, true⟩
  , ⟨Prim.E⁻, Prim.d°, .intra, some .unLivre, false⟩
  , ⟨Prim.D⁺, Prim.C⁺, .inter, some .deuxLivres, true⟩
  , ⟨Prim.D⁺, Prim.D⁻, .casParCas, none, true⟩
  , ⟨Prim.D⁻, Prim.C⁻, .mixte, some .deuxLivres, true⟩
  , ⟨Prim.D⁻, Prim.D⁺, .casParCas, none, true⟩
  , ⟨Prim.e°, Prim.d°, .inter, some .deuxLivres, true⟩
  , ⟨Prim.e°, Prim.D⁻, .inter, some .deuxLivres, true⟩
  , ⟨Prim.e°, Prim.E⁺, .intra, some .unLivre, false⟩
  , ⟨Prim.e°, Prim.P⁻, .intra, some .unLivre, false⟩
  , ⟨Prim.d°, Prim.e°, .inter, some .deuxLivres, true⟩
  , ⟨Prim.d°, Prim.C⁻, .inter, some .deuxLivres, true⟩ ]

def interOuMixte (b : Branche) : Bool := b.nature == .inter || b.nature == .mixte

/-- **Fidélité de la transcription** (garde) : chaque branche est admise par
    `miroir1809` en lecture composite ; les 27 y sont. -/
theorem branches_fideles_a_la_table :
    branches.length = 27 ∧ branches.all (fun b => porteComposante b.a b.b) = true := by
  decide

/-- **Constat (texte) — la colonne d'origine ne satisfait pas B7.** En lecture
    composite, 8 des 15 branches inter-acteurs ou mixtes échouent au contrôle
    « un couple `X ↔ Y` inter-acteurs exige que la ligne `Y` porte `X` ». -/
theorem la_colonne_d_origine_ne_satisfait_pas_B7 :
    (branches.filter interOuMixte).length = 15
  ∧ (branches.filter (fun b => interOuMixte b && !porteComposante b.b b.a)).map
      (fun b => (b.a, b.b)) =
      [(Prim.P⁺, Prim.D⁺), (Prim.P⁻, Prim.C⁺), (Prim.E⁺, Prim.D⁺), (Prim.E⁺, Prim.C⁺),
       (Prim.E⁺, Prim.D⁻), (Prim.E⁻, Prim.C⁻), (Prim.E⁻, Prim.D⁺), (Prim.d°, Prim.C⁻)] := by
  decide

/-- **Pourquoi (c) précède (a) (texte).** Le décompte dépend de la lecture du
    « + » : 10 échecs en lecture littérale, 8 en lecture composite. -/
theorem le_decompte_depend_de_la_lecture_du_plus :
    (branches.filter (fun b => interOuMixte b && !porteLitteral b.b b.a)).length = 10
  ∧ (branches.filter (fun b => interOuMixte b && !porteComposante b.b b.a)).length = 8 := by
  decide

/-- **Sous la colonne dédoublée (texte), restent exactement quatre lacunes** :
    parmi les branches à deux livres, seules `E+→D+`, `E+→C+`, `E−→C−` et `d→C−`
    ne sont pas réciproques. Elles sont traitées cas par cas (arbitrage A8).
    `[CORRIGÉ LE 28/09/2026]` La première version affectait « un livre » à `E+→D+` et
    `E+→C+`, que la table dit « chez B » ; elle concluait à deux lacunes
    (`sous_la_colonne_dedoublee_restent_deux_lacunes`, retiré). -/
theorem sous_la_colonne_dedoublee_restent_quatre_lacunes :
    (branches.filter (fun b => b.lieu == some .deuxLivres && !porteComposante b.b b.a)).map
      (fun b => (b.a, b.b)) =
      [(Prim.E⁺, Prim.D⁺), (Prim.E⁺, Prim.C⁺), (Prim.E⁻, Prim.C⁻), (Prim.d°, Prim.C⁻)] := by
  decide

/-- **Le dédoublement ne perd rien (texte)** : toute branche d'origine
    inter-acteurs ou mixte garde sa contrepartie nommée, qu'elle soit
    désormais « un livre » ou « deux livres ». -/
theorem le_dedoublement_conserve_la_contrepartie :
    (branches.filter interOuMixte).all (fun b => b.contrepartieNommee) = true
  ∧ (branches.filter interOuMixte).all
      (fun b => b.lieu == some .unLivre || b.lieu == some .deuxLivres) = true := by
  decide

/-! ## 3. C-3 — « absent de la table » n'implique pas « violation de R1 »

NT-ARCH §8.5.2, arbitrage A8 (18/09) : un couple absent est une **violation**
si le miroir n'existe nulle part, une **lacune** si le miroir existe et
qu'aucune ligne ne l'apparie. -/

inductive StatutCouple where
  | admis | lacune | violation
  deriving DecidableEq, Repr

structure EcritureObservee where
  a : Typage
  b : Type6
  /-- La contrepartie est inscrite dans un autre livre — un fait **extérieur à la table**. -/
  miroirAilleurs : Bool
  deriving DecidableEq, Repr

def statut (e : EcritureObservee) : StatutCouple :=
  if decide (e.b ∈ miroir1809 e.a) then .admis
  else if e.miroirAilleurs then .lacune else .violation

/-- **Un couple absent a deux issues.** `P− ↔ ∅` (écriture unilatérale) est une
    violation ; `C− ↔ E−`, la lacune `E−→C−` vue du livre de l'apporteur, dont
    le miroir est inscrit chez l'émetteur, est une lacune. -/
theorem absent_n_implique_pas_violation :
    statut ⟨Prim.P⁻, [], false⟩ = .violation
  ∧ ¬ (([Prim.E⁻] : Type6) ∈ miroir1809 Prim.C⁻)
  ∧ statut ⟨Prim.C⁻, [Prim.E⁻], true⟩ = .lacune := by
  decide

/-- **Le statut ne se lit pas sur la table seule** : même couple, deux statuts,
    selon que le miroir est inscrit ailleurs. Un contrôle binaire sur la table
    (« admis / non admis ») ne sépare donc pas la violation de la lacune. -/
theorem le_statut_ne_se_lit_pas_sur_la_table :
    ∃ e₁ e₂ : EcritureObservee, e₁.a = e₂.a ∧ e₁.b = e₂.b ∧ statut e₁ ≠ statut e₂ :=
  ⟨⟨Prim.C⁻, [Prim.E⁻], true⟩, ⟨Prim.C⁻, [Prim.E⁻], false⟩, rfl, rfl, by decide⟩

/-! ## 4. C-14 — la troisième arité (B7) et PR-20

PR-20 modélise **deux** livres (`Creance := Actor → Actor → Bool`). B7 exige
d'une écriture à trois livres **l'identité du tiers et la nature de ce qui
s'inscrit chez lui**. Identités codées par `Nat` (pas de `String`). -/

structure EcritureArite where
  lieu            : Lieu
  contrepartie    : Option Nat
  tiers           : Option Nat
  natureChezTiers : Option Nat
  deriving DecidableEq, Repr

def bienFormeeArite (e : EcritureArite) : Bool :=
  match e.lieu with
  | .unLivre     => true
  | .deuxLivres  => e.contrepartie.isSome
  | .troisLivres => e.contrepartie.isSome && e.tiers.isSome && e.natureChezTiers.isSome

/-- **Trois livres sans tiers nommé : mal formée.** -/
theorem trois_livres_sans_tiers_mal_formee (e : EcritureArite)
    (h₁ : e.lieu = .troisLivres) (h₂ : e.tiers = none) : bienFormeeArite e = false := by
  simp [bienFormeeArite, h₁, h₂]

/-- **Témoin discriminant** : le tiers nommé, avec la nature de ce qui
    s'inscrit chez lui, rend l'écriture bien formée. -/
theorem trois_livres_temoin_discriminant :
    bienFormeeArite ⟨.troisLivres, some 1, some 2, some 0⟩ = true
  ∧ bienFormeeArite ⟨.troisLivres, some 1, none, some 0⟩ = false := by
  decide

/-- **La troisième arité n'est pas la deuxième** (non-implication) : une
    écriture bien formée à deux livres, relue à trois livres, ne l'est plus.
    Le modèle de PR-20, à deux livres, ne porte donc pas la garde de B7. -/
theorem la_troisieme_arite_n_est_pas_la_deuxieme :
    ∃ e : EcritureArite, e.lieu = .deuxLivres ∧ bienFormeeArite e = true
      ∧ bienFormeeArite { e with lieu := .troisLivres } = false :=
  ⟨⟨.deuxLivres, some 1, none, none⟩, rfl, rfl, rfl⟩

/-! ## 5. Lecture non orientée — décisions n° 73 et 74 (4 décembre 2026)

NT-ARCH §8.5.2 : la table se lit sans orientation (n° 73) ; la paire `d ↔ e` admet aussi
l'intra-écriture, déclarée cas par cas comme `D+ ↔ D−` (n° 74). La décision n° 75 porte sur la
table §8.5.5 (charge à payer `e ↔ E+`, intra-écriture), dont la branche `e ↔ E+` est déjà
intra-écriture ici : elle ne change rien à `branches`.

§1-§2 restent vrais **du texte orienté** de la table ; la présente section formalise la lecture
en vigueur. `[CHANGEMENT DE BASE TRACÉ — décision n° 73]` -/

/-- Les branches au 04/12 : celles du 28/09, la paire `d ↔ e` passant à « cas par cas »
    (n° 74 : inter-acteurs, deux livres ; ou intra-écriture, un livre). -/
def branches0412 : List Branche :=
  branches.map (fun b =>
    if (b.a == Prim.e° && b.b == Prim.d°) || (b.a == Prim.d° && b.b == Prim.e°)
    then { b with nature := .casParCas, lieu := none } else b)

/-- La paire `x ↔ y` est portée par la table, dans un sens ou dans l'autre. -/
def pairePortee (x y : Typage) : Bool := porteComposante x y || porteComposante y x

/-- Les branches **branchesSimples** : celles dont la contrepartie est portée seule (lecture littérale
    du « + »). La branche `D− → C−` de `branches` code le composite `C− + e` par sa composante
    `C−` ; elle n'est pas simple, et la paire `D− ↔ C− + e` est distincte de la paire `C− ↔ D−`. -/
def branchesSimples (l : List Branche) : List Branche := l.filter (fun b => porteLitteral b.a b.b)

/-- Deux branches branchesSimples écrites dans les deux sens s'accordent sur leur nature et leur lieu. -/
def accordDesPaires (l : List Branche) : Bool :=
  (branchesSimples l).all (fun b₁ => (branchesSimples l).all (fun b₂ =>
    !(b₁.a == b₂.b && b₁.b == b₂.a) || (b₁.nature == b₂.nature && b₁.lieu == b₂.lieu)))

/-- **Fidélité (texte).** Vingt-sept branches, toutes portées ; seule la paire `d ↔ e` change,
    et ses deux sens sont déclarés cas par cas. -/
theorem branches0412_fideles :
    branches0412.length = 27
  ∧ branches0412.all (fun b => pairePortee b.a b.b) = true
  ∧ ((branches0412.filter (fun b => b.nature == .casParCas)).map (fun b => (b.a, b.b))) =
      [(Prim.D⁺, Prim.D⁻), (Prim.D⁻, Prim.D⁺), (Prim.e°, Prim.d°), (Prim.d°, Prim.e°)] := by
  decide

/-- **Les quatre lacunes de réciprocité sont levées par construction (texte).** Parmi les
    branches à deux livres, aucune paire n'est sans réciproque ; les quatre de
    `sous_la_colonne_dedoublee_restent_quatre_lacunes` sont portées. -/
theorem en_lecture_non_orientee_aucune_lacune_de_reciprocite :
    (branches0412.filter (fun b => b.lieu == some .deuxLivres && !pairePortee b.b b.a)) = []
  ∧ [(Prim.E⁺, Prim.D⁺), (Prim.E⁺, Prim.C⁺), (Prim.E⁻, Prim.C⁻), (Prim.d°, Prim.C⁻)].all
      (fun xy => pairePortee xy.2 xy.1) = true := by
  decide

/-- **La condition de réfutation de la décision n° 73, éprouvée (texte).** Parmi les branches
    branchesSimples, les six paires écrites dans les deux sens (douze branches) portent la même nature et
    le même lieu dans chaque sens. La seule autre coïncidence, `C− → D−` (inter-acteurs) et
    `D− → C−` (mixte), oppose une paire simple et un composite (`branchesSimples`) : ce ne sont pas les
    mêmes paires. **Témoin discriminant** : si la seule branche `d → e` avait été déclarée cas
    par cas, sans `e → d`, le contrôle échouerait — il ne vaut donc pas par construction. -/
theorem les_paires_ecrites_deux_fois_s_accordent :
    ((branchesSimples branches0412).filter
      (fun b => (branchesSimples branches0412).any (fun c => c.a == b.b && c.b == b.a))).length = 12
  ∧ accordDesPaires branches0412 = true
  ∧ accordDesPaires (branches.map (fun b =>
      if b.a == Prim.d° && b.b == Prim.e° then { b with nature := .casParCas, lieu := none } else b))
      = false := by
  decide

/-- Statut d'un couple observé, en lecture non orientée. -/
def statutPaire (e : EcritureObservee) : StatutCouple :=
  if admisPaire e.a e.b then .admis
  else if e.miroirAilleurs then .lacune else .violation

/-- **Un couple absent a toujours deux issues, avec un nouveau témoin de lacune.** `P− ↔ ∅`
    reste une violation ; `C− ↔ E−`, témoin de lacune en lecture orientée, est apparié
    (paire `E− ↔ C−`) ; `D− ↔ d` — la remise de dette fusionnée dans le livre du débiteur
    (§8.5.5, `m`, ABSENT), dont le miroir `C−` est inscrit chez le créancier — est une lacune. -/
theorem absent_n_implique_pas_violation_non_oriente :
    statutPaire ⟨Prim.P⁻, [], false⟩ = .violation
  ∧ statutPaire ⟨Prim.C⁻, [Prim.E⁻], true⟩ = .admis
  ∧ statut ⟨Prim.C⁻, [Prim.E⁻], true⟩ = .lacune
  ∧ statutPaire ⟨Prim.D⁻, [Prim.d°], true⟩ = .lacune := by
  decide

/-- **Le statut ne se lit toujours pas sur la table seule** : même couple `D− ↔ d`, deux
    statuts, selon que le miroir est inscrit ailleurs. -/
theorem le_statut_ne_se_lit_pas_sur_la_table_non_oriente :
    ∃ e₁ e₂ : EcritureObservee, e₁.a = e₂.a ∧ e₁.b = e₂.b ∧ statutPaire e₁ ≠ statutPaire e₂ :=
  ⟨⟨Prim.D⁻, [Prim.d°], true⟩, ⟨Prim.D⁻, [Prim.d°], false⟩, rfl, rfl, by decide⟩

/-! ## 6. La table au 8 décembre 2026 — décisions n° 102 et 104

NT-ARCH §8.5.1 et §8.5.2. **Décision n° 102** : `e` est inscrit par le livre qui cède ou consomme,
`d` par le livre qui obtient (lecture par le résultat du livre) ; elle change des gloses, aucune
paire. **Décision n° 104** : trois paires versées, toutes **intra-écriture, contrepartie nommée** —
`d ↔ C+` (vente à crédit d'une prestation), `e ↔ C−` (règlement d'une créance par une prestation
reçue), `d ↔ D−` (règlement d'une dette par une prestation rendue, **sous condition**) ; `C+ ↔ D+`
et `C− ↔ D−` en intra-écriture sont déclarées **hors domaine** (comptabilité tenue), ce que code
l'absence de lieu « un livre » pour ces paires.

§1-§5 restent vrais des textes du 18/09 et du 04/12. `[CHANGEMENT DE BASE TRACÉ — n° 104]` -/

/-- La table au 08/12 : `miroir1809` et les trois paires de la décision n° 104, portées sur les
    deux lignes de chaque paire (la table pose ses couples de façon réciproque). -/
def miroir0812 : Typage → List Type6
  | ⟨Prim.C, Signe.plus⟩   => [[Prim.D⁺], [Prim.d°]]
  | ⟨Prim.C, Signe.moins⟩  => [[Prim.D⁻], [Prim.e°]]
  | ⟨Prim.D, Signe.moins⟩  => [[Prim.C⁻, Prim.e°], [Prim.D⁺], [Prim.d°]]
  | ⟨Prim.e, Signe.neutre⟩ => [[Prim.d°], [Prim.D⁻], [Prim.E⁺], [Prim.P⁻], [Prim.C⁻]]
  | ⟨Prim.d, Signe.neutre⟩ => [[Prim.e°], [Prim.C⁻], [Prim.C⁺], [Prim.D⁻]]
  | t                      => miroir1809 t

/-- Admission d'une paire sans orientation, sur la table au 08/12 (patron de `admisPaire`). -/
def admisPaire0812 (a : Typage) (b : Type6) : Bool :=
  decide (b ∈ miroir0812 a) ||
    (match b with
     | [x] => decide ([a] ∈ miroir0812 x)
     | _   => false)

/-- Les branches au 08/12 : celles du 04/12 et six branches nouvelles (trois paires, chacune
    dans ses deux sens), intra-écriture, un livre, contrepartie nommée. -/
def branches0812 : List Branche :=
  branches0412 ++
  [ ⟨Prim.C⁺, Prim.d°, .intra, some .unLivre, true⟩
  , ⟨Prim.d°, Prim.C⁺, .intra, some .unLivre, true⟩
  , ⟨Prim.C⁻, Prim.e°, .intra, some .unLivre, true⟩
  , ⟨Prim.e°, Prim.C⁻, .intra, some .unLivre, true⟩
  , ⟨Prim.D⁻, Prim.d°, .intra, some .unLivre, true⟩
  , ⟨Prim.d°, Prim.D⁻, .intra, some .unLivre, true⟩ ]

/-- **Fidélité (texte).** Trente-trois branches, toutes portées par `miroir0812` sans
    orientation ; la décision n° 104 ajoute exactement trois paires, absentes de la table du
    04/12, et ne retire rien. -/
theorem branches0812_fideles :
    branches0812.length = 33
  ∧ branches0812.all (fun b => admisPaire0812 b.a [b.b]) = true
  ∧ [(Prim.d°, Prim.C⁺), (Prim.e°, Prim.C⁻), (Prim.d°, Prim.D⁻)].all
      (fun xy => admisPaire0812 xy.1 [xy.2] && !admisPaire xy.1 [xy.2]) = true
  ∧ tousLesTypages.all (fun a => tousLesTypages.all
      (fun x => !admisPaire a [x] || admisPaire0812 a [x])) = true := by
  decide

/-- **L'asymétrie existentielle survit à la décision n° 104 (texte).** -/
theorem seul_E_plus_admet_le_vide_0812 :
    (tousLesTypages.filter (fun a => admisPaire0812 a [])) = [Prim.E⁺] := by
  decide

/-- **La condition de réfutation de la décision n° 73 tient sur la table au 08/12 (texte)** :
    les paires écrites dans les deux sens portent la même nature et le même lieu. -/
theorem les_paires_ecrites_deux_fois_s_accordent_0812 :
    branches0812.all (fun b₁ => branches0812.all (fun b₂ =>
      !(b₁.a == b₂.b && b₁.b == b₂.a && porteLitteral b₁.a b₁.b == porteLitteral b₂.a b₂.b)
      || (b₁.nature == b₂.nature && b₁.lieu == b₂.lieu))) = true := by
  decide

/-- Statut d'un couple observé, sur la table au 08/12. -/
def statutPaire0812 (e : EcritureObservee) : StatutCouple :=
  if admisPaire0812 e.a e.b then .admis
  else if e.miroirAilleurs then .lacune else .violation

/-- **Un nouveau témoin de lacune.** `D− ↔ d` est désormais dans la table (sous condition, voir
    ci-dessous) ; le témoin de lacune devient `P+ ↔ d` — la vente d'un service au comptant sous sa
    forme fusionnée (§8.5.5, `k`), dont le miroir est inscrit chez l'acheteur. `P− ↔ ∅` reste une
    violation. -/
theorem absent_n_implique_pas_violation_0812 :
    statutPaire0812 ⟨Prim.P⁻, [], false⟩ = .violation
  ∧ statutPaire0812 ⟨Prim.D⁻, [Prim.d°], true⟩ = .admis
  ∧ statutPaire ⟨Prim.D⁻, [Prim.d°], true⟩ = .lacune
  ∧ statutPaire0812 ⟨Prim.P⁺, [Prim.d°], true⟩ = .lacune := by
  decide

/-- **Le statut ne se lit toujours pas sur la table seule** : même couple `P+ ↔ d`, deux statuts. -/
theorem le_statut_ne_se_lit_pas_sur_la_table_0812 :
    ∃ e₁ e₂ : EcritureObservee, e₁.a = e₂.a ∧ e₁.b = e₂.b ∧ statutPaire0812 e₁ ≠ statutPaire0812 e₂ :=
  ⟨⟨Prim.P⁺, [Prim.d°], true⟩, ⟨Prim.P⁺, [Prim.d°], false⟩, rfl, rfl, by decide⟩

/-- Une écriture `D− ↔ d` dans le livre du débiteur, avec les deux déclarations que la décision
    n° 104 exige. -/
structure ReglementParPrestation where
  /-- La contrepartie `C−` (le créancier) est nommée. -/
  creancierNomme : Bool
  /-- Le livre du créancier porte le miroir `e ↔ d` (il consomme la prestation reçue). -/
  miroirChezLeCreancier : Bool
  deriving DecidableEq, Repr

def bienFormeeDmoinsD (x : ReglementParPrestation) : Bool :=
  x.creancierNomme && x.miroirChezLeCreancier

/-- **La remise de dette fusionnée reste refusée** (§8.5.5, `m`) : la paire `D− ↔ d` est dans la
    table, mais sans créancier nommé ni effort chez lui, l'écriture n'est pas bien formée. -/
theorem la_remise_fusionnee_reste_refusee :
    admisPaire0812 Prim.D⁻ [Prim.d°] = true ∧ bienFormeeDmoinsD ⟨false, false⟩ = false := by
  decide

/-- **Témoin discriminant** : chacune des deux déclarations est requise. -/
theorem reglement_par_prestation_temoin_discriminant :
    bienFormeeDmoinsD ⟨true, true⟩ = true
  ∧ bienFormeeDmoinsD ⟨true, false⟩ = false
  ∧ bienFormeeDmoinsD ⟨false, true⟩ = false := by
  decide

/-- **Hors domaine (texte)** : `C+ ↔ D+` et `C− ↔ D−` sont portées par la table, mais aucune de
    leurs branches n'a le lieu « un livre » ; elles ne s'inscrivent qu'entre deux livres. -/
theorem engagements_reciproques_hors_domaine_dans_un_livre :
    admisPaire0812 Prim.C⁺ [Prim.D⁺] = true ∧ admisPaire0812 Prim.C⁻ [Prim.D⁻] = true
  ∧ (branches0812.filter (fun b =>
      ((b.a == Prim.C⁺ && b.b == Prim.D⁺) || (b.a == Prim.D⁺ && b.b == Prim.C⁺)
       || (b.a == Prim.C⁻ && b.b == Prim.D⁻)) && b.lieu == some .unLivre)) = [] := by
  decide


/-! ## 7. La table au 10 décembre 2026 — décision D-i5 (option B)

NT-ARCH §8.5.1, §8.5.2, §8.5.5. **Décision D-i5 du porteur, option B** (fichier d'état du set
n° 150) : sous la lecture par le résultat du livre (n° 102), le `e` de la ligne composite
`D− ↔ C− + e` n'a pas de lecture comptable (« un remboursement n'est pas une charge »). La ligne
est **retirée** : l'extinction s'écrit `D− ↔ C−` entre deux livres (PR-20), et l'effort qui la
fonde s'écrit à part, `e ↔ d`, chez qui le fournit et chez qui le reçoit (décision n° 210,
28/12/2026 : `d` chez qui l'accomplit, `e` chez qui le reçoit ; la paire, non orientée, est
inchangée). Le règlement en trésorerie reçoit une ligne composite `P− + D− ↔ P+ + C−` (option B-3a), qui, comme la ligne
composite de la décision 5, n'est pas contrôlée par ce fichier. Une extinction par **exécution**
nomme l'écriture d'effort ou de règlement qui la fonde ; une remise, une prescription ou la
disparition de l'objet n'en exige pas (PR-26, `ModeExtinction`).

§1-§6 restent vrais des textes du 18/09, du 04/12 et du 08/12. `[CHANGEMENT DE BASE TRACÉ — D-i5]` -/

/-- La table au 10/12 : `miroir0812`, la ligne `D−` sans le composite `C− + e` ; elle porte
    désormais `C−` seul (extinction), réciproque de la ligne `C−`. -/
def miroir1012 : Typage → List Type6
  | ⟨Prim.D, Signe.moins⟩  => [[Prim.C⁻], [Prim.D⁺], [Prim.d°]]
  | t                      => miroir0812 t

def admisPaire1012 (a : Typage) (b : Type6) : Bool :=
  decide (b ∈ miroir1012 a) ||
    (match b with
     | [x] => decide ([a] ∈ miroir1012 x)
     | _   => false)

/-- Les branches au 10/12 : la branche `D− → C−` qui codait le composite (`.mixte`) devient
    l'extinction simple, inter-acteurs, deux livres. -/
def branches1012 : List Branche :=
  branches0812.map (fun b =>
    if b.a == Prim.D⁻ && b.b == Prim.C⁻ then { b with nature := .inter } else b)

/-- **Fidélité (texte).** Trente-trois branches, toutes portées par `miroir1012` ; une seule
    change, la branche `D− → C−`, de mixte à inter-acteurs. -/
theorem branches1012_fideles :
    branches1012.length = 33
  ∧ branches1012.all (fun b => admisPaire1012 b.a [b.b]) = true
  ∧ (List.zip branches0812 branches1012).filter (fun p => p.1 != p.2) =
      [(⟨Prim.D⁻, Prim.C⁻, .mixte, some .deuxLivres, true⟩, ⟨Prim.D⁻, Prim.C⁻, .inter, some .deuxLivres, true⟩)] := by
  decide

/-- **Le composite d'extinction est retiré (texte).** -/
theorem le_composite_d_extinction_est_retire :
    admisPaire0812 Prim.D⁻ [Prim.C⁻, Prim.e°] = true
  ∧ admisPaire1012 Prim.D⁻ [Prim.C⁻, Prim.e°] = false := by
  decide

/-- **L'asymétrie existentielle survit à D-i5 (texte).** -/
theorem seul_E_plus_admet_le_vide_1012 :
    (tousLesTypages.filter (fun a => admisPaire1012 a [])) = [Prim.E⁺] := by
  decide

/-- **La condition de réfutation de la décision n° 73 tient sur la table au 10/12 (texte).** -/
theorem les_paires_ecrites_deux_fois_s_accordent_1012 :
    branches1012.all (fun b₁ => branches1012.all (fun b₂ =>
      !(b₁.a == b₂.b && b₁.b == b₂.a)
      || (b₁.nature == b₂.nature && b₁.lieu == b₂.lieu))) = true := by
  decide

/-- **L'extinction et l'effort s'écrivent à part** : `D− ↔ C−` et `e ↔ d` restent admis. -/
theorem l_extinction_et_l_effort_s_ecrivent_a_part :
    admisPaire1012 Prim.D⁻ [Prim.C⁻] = true ∧ admisPaire1012 Prim.C⁻ [Prim.D⁻] = true
  ∧ admisPaire1012 Prim.e° [Prim.d°] = true ∧ admisPaire1012 Prim.d° [Prim.e°] = true := by
  decide

/-- **D-i5 ne retire aucune paire simple** : tout couple simple admis au 08/12 l'est au 10/12,
    et réciproquement. -/
theorem aucune_paire_simple_ne_change :
    tousLesTypages.all (fun a => tousLesTypages.all
      (fun x => admisPaire0812 a [x] == admisPaire1012 a [x])) = true := by
  decide

/-- Une extinction écrite : son mode (PR-26) et, le cas échéant, l'écriture d'effort ou de
    règlement qui la fonde (son identifiant). -/
structure ExtinctionEcrite where
  mode      : ProfRegPR26.ModeExtinction
  fondement : Option Nat
  deriving DecidableEq, Repr

/-- Bien formée : une extinction par exécution nomme son fondement ; les autres modes n'en
    exigent pas. -/
def bienFormeeExtinction (x : ExtinctionEcrite) : Bool :=
  x.mode != .realisationVerifiee || x.fondement.isSome

/-- **Une extinction par exécution sans fondement est mal formée.** -/
theorem extinction_par_execution_sans_fondement_mal_formee :
    bienFormeeExtinction ⟨.realisationVerifiee, none⟩ = false := by
  decide

/-- **Témoin discriminant** : le fondement nommé change le verdict. -/
theorem extinction_fondee_temoin_discriminant :
    bienFormeeExtinction ⟨.realisationVerifiee, some 1⟩ = true
  ∧ bienFormeeExtinction ⟨.realisationVerifiee, none⟩ = false := by
  decide

/-- **Une remise n'exige pas de fondement** (NT-ARCH §8.5.5 : la remise est typable en
    `C− ↔ D−` entre deux livres) — non plus la prescription ni la disparition de l'objet. -/
theorem une_remise_n_exige_pas_de_fondement :
    bienFormeeExtinction ⟨.remise, none⟩ = true
  ∧ bienFormeeExtinction ⟨.prescription, none⟩ = true
  ∧ bienFormeeExtinction ⟨.disparitionObjet, none⟩ = true := by
  decide

/-! ## 8. La table au 11 décembre 2026 — décision n° 160 (deux lectures du capital)

NT-ARCH §8.5.1, §8.5.1ter, §8.5.2, §8.5.5. **Décision n° 160 du porteur** (D-q1 à D-q5, 11/12/2026) :
trois paires versées —
`P+ ↔ d` (intra-écriture, un livre, **sans** contrepartie : produit stocké, reprise, variation de
valeur ; base d'évaluation déclarée ; avec une contrepartie, c'est la vente fusionnée, refusée),
`P+ ↔ E+` (intra-écriture, un livre : apport ou réserve écrits dans le seul livre de l'entité,
obligation interne envers les apporteurs — branche C du §8.5.1ter),
`e ↔ D+` (inter-acteurs, un livre, contrepartie nommée : charge à payer à un créancier identifié —
critères des obligations, ch. 16 fig. 16.1 du manuel Richard, Bensadon & Rambaud 2018)
`[CHANGEMENT DE BASE TRACÉ — renverse la n° 75 pour ce seul cas ; la provision reste e ↔ E+]`.
Aucune paire n'est retirée.

Le témoin de lacune `P+ ↔ d` du §6 (`absent_n_implique_pas_violation_0812`) reste vrai **de la table au
08/12** ; sur la table au 11/12, le témoin de lacune devient `D− ↔ P−` (un paiement fondu dans le livre
du débiteur : le règlement est composite, §7).

§1-§7 restent vrais des textes du 18/09, du 04/12, du 08/12 et du 10/12. `[CHANGEMENT DE BASE TRACÉ — n° 160]`
`[VERSEMENT NON COMPILÉ — à compiler par le porteur]` -/

/-- La table au 11/12 : `miroir1012` et les trois paires de la décision n° 160, sur la ligne `P+`
    (`d`, `E+`) et sur la ligne `e` (`D+`) ; la lecture non orientée porte les réciproques. -/
def miroir1112 : Typage → List Type6
  | ⟨Prim.P, Signe.plus⟩   => miroir1012 ⟨Prim.P, Signe.plus⟩ ++ [[Prim.d°], [Prim.E⁺]]
  | ⟨Prim.e, Signe.neutre⟩ => miroir1012 ⟨Prim.e, Signe.neutre⟩ ++ [[Prim.D⁺]]
  | t                      => miroir1012 t

def admisPaire1112 (a : Typage) (b : Type6) : Bool :=
  decide (b ∈ miroir1112 a) ||
    (match b with
     | [x] => decide ([a] ∈ miroir1112 x)
     | _   => false)

/-- Les branches au 11/12 : celles du 10/12 et six branches nouvelles (trois paires, chacune dans
    ses deux sens). -/
def branches1112 : List Branche :=
  branches1012 ++
  [ ⟨Prim.P⁺, Prim.d°, .intra, some .unLivre, false⟩
  , ⟨Prim.d°, Prim.P⁺, .intra, some .unLivre, false⟩
  , ⟨Prim.P⁺, Prim.E⁺, .intra, some .unLivre, false⟩
  , ⟨Prim.E⁺, Prim.P⁺, .intra, some .unLivre, false⟩
  , ⟨Prim.e°, Prim.D⁺, .inter, some .unLivre, true⟩
  , ⟨Prim.D⁺, Prim.e°, .inter, some .unLivre, true⟩ ]

/-- **Fidélité (texte).** Trente-neuf branches, toutes portées par `miroir1112` ; la décision n° 160
    ajoute exactement trois paires, absentes de la table du 10/12, et ne retire rien. -/
theorem branches1112_fideles :
    branches1112.length = 39
  ∧ branches1112.all (fun b => admisPaire1112 b.a [b.b]) = true
  ∧ [(Prim.P⁺, Prim.d°), (Prim.P⁺, Prim.E⁺), (Prim.e°, Prim.D⁺)].all
      (fun xy => admisPaire1112 xy.1 [xy.2] && !admisPaire1012 xy.1 [xy.2]) = true
  ∧ tousLesTypages.all (fun a => tousLesTypages.all
      (fun x => !admisPaire1012 a [x] || admisPaire1112 a [x])) = true := by
  decide

/-- **L'asymétrie existentielle survit à la décision n° 160 (texte).** -/
theorem seul_E_plus_admet_le_vide_1112 :
    (tousLesTypages.filter (fun a => admisPaire1112 a [])) = [Prim.E⁺] := by
  decide

/-- **La condition de réfutation de la décision n° 73 tient sur la table au 11/12 (texte).** -/
theorem les_paires_ecrites_deux_fois_s_accordent_1112 :
    branches1112.all (fun b₁ => branches1112.all (fun b₂ =>
      !(b₁.a == b₂.b && b₁.b == b₂.a)
      || (b₁.nature == b₂.nature && b₁.lieu == b₂.lieu))) = true := by
  decide

/-- Statut d'un couple observé, sur la table au 11/12. -/
def statutPaire1112 (e : EcritureObservee) : StatutCouple :=
  if admisPaire1112 e.a e.b then .admis
  else if e.miroirAilleurs then .lacune else .violation

/-- **Un nouveau témoin de lacune.** `P+ ↔ d` est admis ; `D− ↔ P−` (miroir ailleurs) est une lacune ;
    `P− ↔ ∅` reste une violation. -/
theorem absent_n_implique_pas_violation_1112 :
    statutPaire1112 ⟨Prim.P⁻, [], false⟩ = .violation
  ∧ statutPaire1112 ⟨Prim.P⁺, [Prim.d°], true⟩ = .admis
  ∧ statutPaire0812 ⟨Prim.P⁺, [Prim.d°], true⟩ = .lacune
  ∧ statutPaire1112 ⟨Prim.D⁻, [Prim.P⁻], true⟩ = .lacune := by
  decide

/-- Une écriture `P+ ↔ d` dans un livre : nomme-t-elle une contrepartie, déclare-t-elle sa base ? -/
structure ProduitSansContrepartie where
  contrepartie : Bool
  base         : Bool
  deriving DecidableEq, Repr

/-- Admise : sans contrepartie (avec une contrepartie, c'est la vente fusionnée). -/
def admisProduit (x : ProduitSansContrepartie) : Bool := !x.contrepartie

/-- Bien formée : admise et base déclarée (sinon : inscrite avec le marqueur `[BASE NON DÉCLARÉE]`). -/
def bienFormeeProduit (x : ProduitSansContrepartie) : Bool := admisProduit x && x.base

/-- **La vente fusionnée reste refusée** : même paire, la contrepartie change le verdict. -/
theorem la_vente_fusionnee_reste_refusee :
    admisProduit ⟨true, true⟩ = false ∧ admisProduit ⟨false, true⟩ = true := by
  decide

/-- **Témoin discriminant de la base** : admise sans base, bien formée seulement avec. -/
theorem produit_sans_base_temoin_discriminant :
    admisProduit ⟨false, false⟩ = true
  ∧ bienFormeeProduit ⟨false, false⟩ = false
  ∧ bienFormeeProduit ⟨false, true⟩ = true := by
  decide

/-! ## 9. La table au 11 décembre 2026, suite — décision n° 162 (exemples du manuel)

NT-ARCH §8.5.2, encadré n° 162. **Décision n° 162 du porteur** (corrections K1 à K7, 11/12/2026, issues des exemples
chiffrés de Richard, Bensadon & Rambaud 2018). Deux **paires simples** sont versées (K2) :
`C− ↔ C+` (reclassement d'une créance — effet à recevoir ; trois livres si le débiteur change), symétrique de `D− ↔ D+`,
et `C− ↔ P+` (inter-acteurs, contrepartie nommée : cession de la créance à une banque, ou retour d'un bien contre
annulation de la créance). Les quatre lignes **composites** de K1 et K7 (`C+ ↔ d + D+`, `P+ + C+ ↔ D+`, `P+ + D− ↔ P−`,
`P+ ↔ D+ + E+`) ne sont pas contrôlées par ce fichier, comme les composites des décisions 5 et D-i5.

§1-§8 restent vrais des textes antérieurs. `[CHANGEMENT DE BASE TRACÉ — n° 162]` `[VERSEMENT NON COMPILÉ — à compiler par le porteur]`

**Décisions n° 172 et n° 173 (13/12/2026).** La table n'a pas changé depuis la n° 162 ; les énoncés de ce paragraphe restent
vrais. Mais `D− ↔ P−`, témoin de lacune de `absent_n_implique_pas_violation_1112b`, est **refusé en amont de la table**
par l'ontologie (n° 172) : PR-66 compose le statut de table et la règle amont, et le témoin de lacune **ouvert** devient
`D− ↔ C− + e` (`ProfRegPR66.temoin_de_lacune_apres_172`). `[CHANGEMENT DE BASE TRACÉ — n° 172, n° 173]` -/

/-- La table au 11/12 après la n° 162 : `miroir1112` et la ligne `C−` augmentée de `C+` et `P+`. -/
def miroir1112b : Typage → List Type6
  | ⟨Prim.C, Signe.moins⟩ => miroir1112 ⟨Prim.C, Signe.moins⟩ ++ [[Prim.C⁺], [Prim.P⁺]]
  | t                     => miroir1112 t

def admisPaire1112b (a : Typage) (b : Type6) : Bool :=
  decide (b ∈ miroir1112b a) ||
    (match b with
     | [x] => decide ([a] ∈ miroir1112b x)
     | _   => false)

/-- Les branches après la n° 162 : celles du §8 et quatre branches nouvelles (deux paires, chacune dans ses deux sens). -/
def branches1112b : List Branche :=
  branches1112 ++
  [ ⟨Prim.C⁻, Prim.C⁺, .casParCas, none, true⟩
  , ⟨Prim.C⁺, Prim.C⁻, .casParCas, none, true⟩
  , ⟨Prim.C⁻, Prim.P⁺, .inter, some .unLivre, true⟩
  , ⟨Prim.P⁺, Prim.C⁻, .inter, some .unLivre, true⟩ ]

/-- **Fidélité (texte).** Quarante-trois branches, toutes portées par `miroir1112b` ; la décision n° 162 ajoute exactement
    deux paires simples, absentes de la table du §8, et ne retire rien. -/
theorem branches1112b_fideles :
    branches1112b.length = 43
  ∧ branches1112b.all (fun b => admisPaire1112b b.a [b.b]) = true
  ∧ [(Prim.C⁻, Prim.C⁺), (Prim.C⁻, Prim.P⁺)].all
      (fun xy => admisPaire1112b xy.1 [xy.2] && !admisPaire1112 xy.1 [xy.2]) = true
  ∧ tousLesTypages.all (fun a => tousLesTypages.all
      (fun x => !admisPaire1112 a [x] || admisPaire1112b a [x])) = true := by
  decide

/-- **L'asymétrie existentielle survit à la décision n° 162 (texte).** -/
theorem seul_E_plus_admet_le_vide_1112b :
    (tousLesTypages.filter (fun a => admisPaire1112b a [])) = [Prim.E⁺] := by
  decide

/-- **La condition de réfutation de la décision n° 73 tient après la n° 162 (texte).** -/
theorem les_paires_ecrites_deux_fois_s_accordent_1112b :
    branches1112b.all (fun b₁ => branches1112b.all (fun b₂ =>
      !(b₁.a == b₂.b && b₁.b == b₂.a)
      || (b₁.nature == b₂.nature && b₁.lieu == b₂.lieu))) = true := by
  decide

/-- **Le reclassement d'une créance est le symétrique de celui d'une dette** : même nature (cas par cas), même lieu. -/
theorem le_reclassement_de_creance_est_symetrique :
    admisPaire1112b Prim.C⁻ [Prim.C⁺] = true ∧ admisPaire1112b Prim.D⁻ [Prim.D⁺] = true
  ∧ branches1112b.any (fun b => b.a == Prim.C⁻ && b.b == Prim.C⁺ && b.nature == .casParCas && b.lieu == none) = true
  ∧ branches1112b.any (fun b => b.a == Prim.D⁻ && b.b == Prim.D⁺ && b.nature == .casParCas && b.lieu == none) = true := by
  decide

/-- Statut d'un couple observé, sur la table après la n° 162. -/
def statutPaire1112b (e : EcritureObservee) : StatutCouple :=
  if admisPaire1112b e.a e.b then .admis
  else if e.miroirAilleurs then .lacune else .violation

/-- **Témoin discriminant** : `C− ↔ C+` était une lacune au §8 et est admise ; `D− ↔ P−` reste le témoin de lacune ;
    `P− ↔ ∅` reste une violation. -/
theorem absent_n_implique_pas_violation_1112b :
    statutPaire1112 ⟨Prim.C⁻, [Prim.C⁺], true⟩ = .lacune
  ∧ statutPaire1112b ⟨Prim.C⁻, [Prim.C⁺], true⟩ = .admis
  ∧ statutPaire1112b ⟨Prim.D⁻, [Prim.P⁻], true⟩ = .lacune
  ∧ statutPaire1112b ⟨Prim.P⁻, [], false⟩ = .violation := by
  decide

/-! ## §10 — Reprise d'un produit constaté d'avance (décision n° 192, 22/12/2026, JE-3 du porteur)

La paire `D− ↔ d` est dans la table depuis la n° 104, sous condition. Une seconde manière de remplir la condition est
admise : l'écriture se déclare reprise d'un produit constaté d'avance et nomme sa contrepartie. Le livre du client
manque alors, et ce manque est marqué. `bienFormeeDmoinsD` (§6) n'est pas modifiée. -/

/-- Une écriture `D− ↔ d` dans un livre, avec les trois déclarations possibles. -/
structure ExtinctionContreProduit where
  /-- Le créancier est nommé. -/
  creancierNomme : Bool
  /-- Le livre du créancier porte `e` et `C−`. -/
  miroirChezLeCreancier : Bool
  /-- L'écriture se déclare reprise d'un produit constaté d'avance. -/
  repriseProduitDiffere : Bool
  deriving DecidableEq, Repr

def bienFormeeDmoinsD2212 (x : ExtinctionContreProduit) : Bool :=
  x.creancierNomme && (x.miroirChezLeCreancier || x.repriseProduitDiffere)

/-- Le marqueur : l'écriture est admise sans le livre du client. -/
def livreDuClientAbsent (x : ExtinctionContreProduit) : Bool :=
  bienFormeeDmoinsD2212 x && !x.miroirChezLeCreancier

/-- **Sans déclaration de reprise, la condition de la n° 104 est inchangée.**
    `[GARDE DE NON-RÉGRESSION — VRAIE PAR CONSTRUCTION, DÉCLARÉE]` (NT-ARCH, R-5) Artefact gardé : `bienFormeeDmoinsD` (§6). -/
theorem sans_reprise_la_condition_104_tient :
    ∀ c m : Bool, bienFormeeDmoinsD2212 ⟨c, m, false⟩ = bienFormeeDmoinsD ⟨c, m⟩ := by
  decide

/-- **La remise fusionnée reste refusée**, et la déclaration de reprise ne dispense pas de nommer la contrepartie. -/
theorem la_reprise_ne_dispense_pas_de_nommer :
    ∀ m r : Bool, bienFormeeDmoinsD2212 ⟨false, m, r⟩ = false := by
  decide

/-- **Témoin discriminant** : la reprise nommée est admise ; la même écriture sans déclaration, ou sans nom, est refusée. -/
theorem reprise_de_produit_differe_temoin_discriminant :
    bienFormeeDmoinsD2212 ⟨true, false, true⟩ = true
  ∧ bienFormeeDmoinsD2212 ⟨true, false, false⟩ = false
  ∧ bienFormeeDmoinsD2212 ⟨false, false, true⟩ = false := by
  decide

/-- **Le marqueur ne se lève que sur les reprises** : toute écriture admise sans le livre du client se déclare reprise. -/
theorem livre_du_client_absent_ssi_reprise_seule :
    ∀ c m r : Bool, livreDuClientAbsent ⟨c, m, r⟩ = (c && r && !m) := by
  decide

/-! ## §11 — Sortie hors du résultat, dette éteinte par un aléa (décision n° 198, 23/12/2026 : CP-8 et CP-10 du porteur)

**CP-8.** `E− ↔ P−` entre dans la table : un bien sort et sa valeur restante va aux capitaux, sans charge (instruction M57,
fiche 15 : mise à la réforme). Condition : un motif déclaré et **aucune** contrepartie ; un transfert à un autre titulaire
garde la ligne composite. **CP-10.** `D− ↔ d` reçoit une troisième manière de remplir sa condition : l'aléa qui éteint la dette
est nommé et la clause qui le prévoit est citée (fiches 6 et 38). Les §1 à §10 restent vrais des textes antérieurs.
`[CHANGEMENT DE BASE TRACÉ — n° 198]` `[LIMITE]` La clause est déclarée, non lue. -/

/-- La table au 23/12 : `miroir1112b` et la ligne `E−` augmentée de `P−`. -/
def miroir2312 : Typage → List Type6
  | ⟨Prim.E, Signe.moins⟩ => miroir1112b ⟨Prim.E, Signe.moins⟩ ++ [[Prim.P⁻]]
  | t                     => miroir1112b t

def admisPaire2312 (a : Typage) (b : Type6) : Bool :=
  decide (b ∈ miroir2312 a) ||
    (match b with
     | [x] => decide ([a] ∈ miroir2312 x)
     | _   => false)

/-- Les branches après la n° 198 : celles du §9 et la paire nouvelle, dans ses deux sens. Aucune contrepartie n'est nommée. -/
def branches2312 : List Branche :=
  branches1112b ++
  [ ⟨Prim.E⁻, Prim.P⁻, .intra, some .unLivre, false⟩
  , ⟨Prim.P⁻, Prim.E⁻, .intra, some .unLivre, false⟩ ]

/-- **Fidélité (texte).** Quarante-cinq branches, toutes portées par `miroir2312` ; la décision n° 198 ajoute exactement une
    paire simple, absente de la table du §9, et ne retire rien. -/
theorem branches2312_fideles :
    branches2312.length = 45
  ∧ branches2312.all (fun b => admisPaire2312 b.a [b.b]) = true
  ∧ (admisPaire2312 Prim.E⁻ [Prim.P⁻] && !admisPaire1112b Prim.E⁻ [Prim.P⁻]) = true
  ∧ tousLesTypages.all (fun a => tousLesTypages.all
      (fun x => admisPaire1112b a [x] == admisPaire2312 a [x]
        || (a == Prim.E⁻ && x == Prim.P⁻) || (a == Prim.P⁻ && x == Prim.E⁻))) = true := by
  decide

/-- **L'asymétrie existentielle survit à la décision n° 198 (texte).** -/
theorem seul_E_plus_admet_le_vide_2312 :
    (tousLesTypages.filter (fun a => admisPaire2312 a [])) = [Prim.E⁺] := by
  decide

/-- **La condition de réfutation de la décision n° 73 tient après la n° 198 (texte).** -/
theorem les_paires_ecrites_deux_fois_s_accordent_2312 :
    branches2312.all (fun b₁ => branches2312.all (fun b₂ =>
      !(b₁.a == b₂.b && b₁.b == b₂.a)
      || (b₁.nature == b₂.nature && b₁.lieu == b₂.lieu))) = true := by
  decide

/-- Statut d'un couple observé, sur la table après la n° 198. -/
def statutPaire2312 (e : EcritureObservee) : StatutCouple :=
  if admisPaire2312 e.a e.b then .admis
  else if e.miroirAilleurs then .lacune else .violation

/-- **Témoin discriminant (texte)** : `E− ↔ P−` était une lacune au §9 et est admise ; `D− ↔ P−` reste une lacune de la table ;
    `P− ↔ ∅` reste une violation. -/
theorem absent_n_implique_pas_violation_2312 :
    statutPaire1112b ⟨Prim.E⁻, [Prim.P⁻], true⟩ = .lacune
  ∧ statutPaire2312 ⟨Prim.E⁻, [Prim.P⁻], true⟩ = .admis
  ∧ statutPaire2312 ⟨Prim.D⁻, [Prim.P⁻], true⟩ = .lacune
  ∧ statutPaire2312 ⟨Prim.P⁻, [], false⟩ = .violation := by
  decide

/-- Une écriture `E− ↔ P−` dans un livre : déclare-t-elle son motif, nomme-t-elle une contrepartie ? -/
structure SortieHorsResultat where
  motif        : Bool
  contrepartie : Bool
  deriving DecidableEq, Repr

def bienFormeeSortieHorsResultat (x : SortieHorsResultat) : Bool := x.motif && !x.contrepartie

/-- **Une contrepartie nommée exclut la sortie hors résultat** : c'est un transfert ou une distribution, motif ou non. -/
theorem un_transfert_n_est_pas_une_sortie_hors_resultat :
    ∀ m : Bool, bienFormeeSortieHorsResultat ⟨m, true⟩ = false := by
  decide

/-- **Témoin discriminant** : même paire ; le motif manquant ou la contrepartie nommée change le verdict. -/
theorem sortie_hors_resultat_temoin_discriminant :
    bienFormeeSortieHorsResultat ⟨true, false⟩ = true
  ∧ bienFormeeSortieHorsResultat ⟨false, false⟩ = false
  ∧ bienFormeeSortieHorsResultat ⟨true, true⟩ = false := by
  decide

/-- Une écriture `D− ↔ d`, avec les deux déclarations de la n° 198 en plus de celles du §10. -/
structure ExtinctionParAlea extends ExtinctionContreProduit where
  /-- L'événement qui éteint la dette est nommé. -/
  aleaNomme : Bool
  /-- La clause qui le prévoit est citée. -/
  clauseCitee : Bool
  deriving DecidableEq, Repr

def bienFormeeDmoinsD2312 (x : ExtinctionParAlea) : Bool :=
  bienFormeeDmoinsD2212 x.toExtinctionContreProduit || (x.creancierNomme && x.aleaNomme && x.clauseCitee)

/-- **Sans aléa nommé, la condition de la n° 192 est inchangée.**
    `[GARDE DE NON-RÉGRESSION — VRAIE PAR CONSTRUCTION, DÉCLARÉE]` (NT-ARCH, R-5) Artefact gardé : `bienFormeeDmoinsD2212` (§10). -/
theorem sans_alea_la_condition_192_tient :
    ∀ c m r k : Bool, bienFormeeDmoinsD2312 ⟨⟨c, m, r⟩, false, k⟩ = bienFormeeDmoinsD2212 ⟨c, m, r⟩ := by
  decide

/-- **L'aléa ne dispense pas de nommer le créancier.** -/
theorem l_alea_ne_dispense_pas_de_nommer :
    ∀ m r a k : Bool, bienFormeeDmoinsD2312 ⟨⟨false, m, r⟩, a, k⟩ = false := by
  decide

/-- **Témoin discriminant** : l'aléa nommé avec sa clause est admis ; sans la clause, l'écriture reste une remise fusionnée. -/
theorem dette_eteinte_par_un_alea_temoin_discriminant :
    bienFormeeDmoinsD2312 ⟨⟨true, false, false⟩, true, true⟩ = true
  ∧ bienFormeeDmoinsD2312 ⟨⟨true, false, false⟩, true, false⟩ = false
  ∧ bienFormeeDmoinsD2312 ⟨⟨true, false, false⟩, false, true⟩ = false := by
  decide

end ProfRegPR29
