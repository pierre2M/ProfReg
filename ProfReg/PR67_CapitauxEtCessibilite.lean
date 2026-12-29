import ProfReg.PR11_ObligationNonCessible
import ProfReg.PR59_EcartParDroitEtInclusiviteParInstance
/-!
# PR-67 — Non-substituabilité entre capitaux et cessibilité d'un stock alloué (n° 170, 171, 172)

Proposition de la décision n° 173, lot 2 (13/12/2026). Ensemble Ontologie : `SubstitutionEntreCapitauxShape`,
`CessionIncessibleShape`, `CessibiliteContrediteShape` (§26, critère aligné au n° 172) ; témoins N1-N8, N3b,
NB1-NB6 ; épreuve LIFTS (`L1_substit`, `L1_vente`, `L3_reprise_r`).

**Modèle.** Un stock alloué (budget d'une limite, d'un registre de communalité) porte son capital, le registre qui
l'a alloué et la chose allouée. Les droits de la couche B sur la chose sont une liste d'attributions de jure
(porteur, droit du faisceau — `ProfRegPR59.Droit`). Une sortie du stock est une consommation, un règlement d'une
dette d'un capital, une restitution à un registre ou une cession à un tiers.

**Ce que le fichier établit.**
· **L-8a** : un règlement qui éteint la dette d'un capital avec le stock d'un autre est refusé, quel que soit le
  reste (général).
· **L-8b, critère du n° 172** : la cessibilité **se calcule** depuis les droits quand il y en a — cessible si et
  seulement si l'organisation tient les cinq droits (critère de la couche B pour céder la chose, décision D-d) ;
  la valeur déclarée ne sert qu'en l'absence d'attributions ; aucune valeur par défaut (les quotas d'un marché
  de permis restent cessibles).
· Consommation et restitution au registre qui alloue restent admises (général).
· **Raccord à PR-11** : du côté de la dette, l'obligation n'est jamais transférable (`obligation_non_cessible`) ;
  du côté du stock, un stock incessible ne sort jamais par cession. Les deux faces d'une allocation sont fermées
  au transfert — ce que PR-11 appelle, pour l'écriture porteuse de valeur et cessible, un crédit carbone.

**Ce qu'il n'établit pas.** La position de Hohfeld des attributions (D-g) et leur statut autre que de jure ne
sont pas modélisés ; le lot (`mrc:lot`) est supposé connu.
-/

namespace ProfRegPR67

open ProfRegPR59

/-- Un stock alloué : son capital, le registre qui l'a alloué, la chose allouée (identifiants). -/
structure Allocation where
  capital  : Nat
  registre : Nat
  objet    : Nat
  deriving DecidableEq, Repr

/-- Une attribution de jure de la couche B : porteur, droit du faisceau, chose. -/
structure Attribution where
  porteur : Nat
  droit   : Droit
  objet   : Nat
  deriving DecidableEq, Repr

/-- Les cinq droits du faisceau (Schlager & Ostrom 1992). -/
def cinqDroits : List Droit := [.acces, .prelevement, .gestion, .exclusion, .alienation]

/-- L'organisation tient-elle de jure les cinq droits sur la chose ? -/
def proprietaire (ds : List Attribution) (org objet : Nat) : Bool :=
  cinqDroits.all (fun d => ds.any (fun x => x.porteur == org && x.droit == d && x.objet == objet))

/-- Des attributions existent-elles sur la chose ? -/
def attributionsSur (ds : List Attribution) (objet : Nat) : Bool := ds.any (fun x => x.objet == objet)

/-- **Cessibilité calculée** (n° 172) : `none` sans attribution sur la chose ; sinon, cessible si et seulement si
    l'organisation est propriétaire. -/
def cessibiliteCalculee (ds : List Attribution) (org : Nat) (a : Allocation) : Option Bool :=
  if attributionsSur ds a.objet then some (proprietaire ds org a.objet) else none

/-- **Incessible** : calculée incessible ; ou, à défaut d'attributions, déclarée incessible. Sans l'un ni l'autre,
    le stock n'est pas incessible (aucune valeur par défaut). -/
def incessible (ds : List Attribution) (org : Nat) (a : Allocation) (declaree : Option Bool) : Bool :=
  match cessibiliteCalculee ds org a with
  | some c => !c
  | none   => declaree == some false

/-- Les sorties d'un stock alloué. -/
inductive Sortie where
  | consommation
  | reglement (capitalDette : Nat)
  | restitution (registre : Nat)
  | cession (tiers : Nat)
  deriving DecidableEq, Repr

/-- **Sortie admise** : la consommation toujours ; un règlement seulement envers le même capital (L-8a) ; une
    restitution au registre qui alloue toujours, à un autre seulement si le stock est cessible ; une cession
    seulement si le stock n'est pas incessible (L-8b). -/
def sortieAdmise (ds : List Attribution) (org : Nat) (a : Allocation) (declaree : Option Bool) : Sortie → Bool
  | .consommation  => true
  | .reglement k   => k == a.capital
  | .restitution r => r == a.registre || !incessible ds org a declaree
  | .cession _     => !incessible ds org a declaree

/-- **Cessibilité contredite** : une valeur déclarée qui diffère de la valeur calculée (signal, n° 171-172). -/
def cessibiliteContredite (ds : List Attribution) (org : Nat) (a : Allocation) (declaree : Option Bool) : Bool :=
  match cessibiliteCalculee ds org a, declaree with
  | some c, some d => c != d
  | _, _           => false

variable (ds : List Attribution) (org : Nat) (a : Allocation) (declaree : Option Bool)

/-! ## 1. Énoncés généraux -/

/-- **L-8a.** Un règlement envers un autre capital est refusé, quels que soient les droits et la déclaration. -/
theorem substitution_refusee (k : Nat) (h : k ≠ a.capital) :
    sortieAdmise ds org a declaree (.reglement k) = false := by
  simp [sortieAdmise, h]

/-- La consommation est toujours admise. -/
theorem consommation_admise : sortieAdmise ds org a declaree .consommation = true := rfl

/-- Le règlement d'une dette envers le même capital est toujours admis. -/
theorem reglement_meme_capital_admis : sortieAdmise ds org a declaree (.reglement a.capital) = true :=
  decide_eq_true rfl

/-- La restitution au registre qui alloue est toujours admise (reprise par le fonds, Gibassier ch. 9). -/
theorem restitution_au_registre_admise : sortieAdmise ds org a declaree (.restitution a.registre) = true := by
  show (a.registre == a.registre || !incessible ds org a declaree) = true
  rw [show (a.registre == a.registre) = true from decide_eq_true rfl]; rfl

/-- **Les droits priment la déclaration** : dès que des attributions existent sur la chose, la valeur déclarée
    n'intervient plus. -/
theorem les_droits_priment (h : attributionsSur ds a.objet = true) (d₁ d₂ : Option Bool) :
    incessible ds org a d₁ = incessible ds org a d₂ := by
  simp [incessible, cessibiliteCalculee, h]

/-- **Critère commun avec la couche B** (D-d) : quand des attributions existent, le stock est incessible si et
    seulement si l'organisation ne tient pas les cinq droits. -/
theorem critere_commun_couche_B (h : attributionsSur ds a.objet = true) :
    incessible ds org a declaree = !proprietaire ds org a.objet := by
  simp [incessible, cessibiliteCalculee, h]

/-- **Aucune valeur par défaut** : sans attribution ni déclaration, la cession est admise (quotas d'un marché de
    permis). -/
theorem aucune_valeur_par_defaut (h : attributionsSur ds a.objet = false) :
    sortieAdmise ds org a none (.cession 0) = true := by
  simp [sortieAdmise, incessible, cessibiliteCalculee, h]

/-! ## 2. Raccord à PR-11 -/

/-- **Les deux faces d'une allocation sont fermées au transfert.** Du côté de la dette, aucune obligation n'est
    transférable, pour tout régime de dévolution (PR-11) ; du côté du stock, un stock incessible ne sort pas par
    cession. -/
theorem allocation_fermee_au_transfert {A : Type} (r : ProfRegPR11.RegimeDevolution A)
    (o : ProfRegPR11.Obligation A) (b : A) (t : Nat) (h : incessible ds org a declaree = true) :
    ProfRegPR11.appliquer r o (ProfRegPR11.Evenement.transfert b) = none
  ∧ sortieAdmise ds org a declaree (.cession t) = false := by
  refine ⟨ProfRegPR11.obligation_non_cessible r o b, ?_⟩
  simp [sortieAdmise, h]

/-! ## 3. Témoins (ceux de l'ontologie) -/

/-- Le budget de la rivière (témoins N, NB) : registre 1, capital 1 ; organisation 10 ; tiers 20. -/
def budgetB1 : Allocation := ⟨1, 1, 101⟩
def budgetB2 : Allocation := ⟨1, 1, 102⟩
def budgetB3 : Allocation := ⟨1, 1, 103⟩
def budgetN1 : Allocation := ⟨1, 1, 100⟩

/-- Les attributions des témoins NB : B1, usage seul ; B2, les cinq droits ; B3, aliénation sans exclusion. -/
def droitsTemoins : List Attribution :=
  [ ⟨10, .acces, 101⟩, ⟨10, .prelevement, 101⟩, ⟨1, .exclusion, 101⟩, ⟨1, .alienation, 101⟩
  , ⟨10, .acces, 102⟩, ⟨10, .prelevement, 102⟩, ⟨10, .gestion, 102⟩, ⟨10, .exclusion, 102⟩, ⟨10, .alienation, 102⟩
  , ⟨10, .acces, 103⟩, ⟨10, .alienation, 103⟩, ⟨1, .exclusion, 103⟩ ]

/-- **Les verdicts des témoins de l'ontologie** : N3 et N3b (substitution) et N4, NB2, NB6 (cession) refusés ;
    N2 (règlement même capital), N5 (restitution), N6 (consommation), NB4 (droits complets) admis. -/
theorem verdicts_des_temoins :
    sortieAdmise droitsTemoins 10 budgetN1 (some false) (.reglement 2) = false      -- N3, N3b
  ∧ sortieAdmise droitsTemoins 10 budgetN1 (some false) (.cession 20) = false       -- N4
  ∧ sortieAdmise droitsTemoins 10 budgetN1 (some false) (.reglement 1) = true       -- N2
  ∧ sortieAdmise droitsTemoins 10 budgetN1 (some false) (.restitution 1) = true     -- N5
  ∧ sortieAdmise droitsTemoins 10 budgetN1 (some false) .consommation = true        -- N6
  ∧ sortieAdmise droitsTemoins 10 budgetB1 none (.cession 20) = false               -- NB2
  ∧ sortieAdmise droitsTemoins 10 budgetB2 (some false) (.cession 20) = true        -- NB4
  ∧ sortieAdmise droitsTemoins 10 budgetB3 none (.cession 20) = false := by         -- NB6
  decide

/-- **Témoin discriminant du n° 172** : l'aliénation sans l'exclusion ne suffit plus (NB6) ; les cinq droits
    suffisent (NB4). -/
theorem alienation_sans_exclusion_ne_suffit_pas :
    proprietaire droitsTemoins 10 103 = false
  ∧ proprietaire droitsTemoins 10 102 = true
  ∧ droitsTemoins.any (fun x => x.porteur == 10 && x.droit == .alienation && x.objet == 103) = true := by
  decide

/-- **Cessibilité contredite** (NB3) : déclarée incessible, calculée cessible ; et non contredite quand elle
    concorde (NB1 sans déclaration). -/
theorem cessibilite_contredite_temoin :
    cessibiliteContredite droitsTemoins 10 budgetB2 (some false) = true
  ∧ cessibiliteContredite droitsTemoins 10 budgetB1 none = false
  ∧ cessibiliteContredite droitsTemoins 10 budgetB1 (some false) = false := by
  decide

/-! ## 4. Lot 5 (n° 173) — la cession d'une chose irréversible

`CessionIrreversibleShape` (couche B, décision D-d ; NT-G6 §4.3) : la cession d'une chose déclarée irréversible
déclenche R-INTERDIT-ABSOLU, **quels que soient les droits** du cédant. Le critère des cinq droits (§1) ne suffit donc
pas : un propriétaire de plein droit ne cède pas une chose irréversible. -/

/-- Une cession est admise si la chose n'est pas irréversible et si le stock n'est pas incessible. -/
def cessionAdmise (ds : List Attribution) (org : Nat) (a : Allocation) (declaree : Option Bool)
    (irreversible : Bool) (t : Nat) : Bool :=
  !irreversible && sortieAdmise ds org a declaree (.cession t)

/-- **L'irréversibilité prime les droits** : une chose irréversible n'est jamais cédée. -/
theorem la_chose_irreversible_ne_se_cede_pas (t : Nat) :
    cessionAdmise ds org a declaree true t = false := by
  simp [cessionAdmise]

/-- **Témoin discriminant** (R-7) : même propriétaire de plein droit (budget B2 des témoins), la déclaration
    d'irréversibilité change le verdict. -/
theorem irreversible_temoin_discriminant :
    cessionAdmise droitsTemoins 10 budgetB2 none false 20 = true
  ∧ cessionAdmise droitsTemoins 10 budgetB2 none true 20 = false := by
  decide

end ProfRegPR67
