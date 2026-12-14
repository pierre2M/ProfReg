import ProfReg.PR29_TableArites
/-!
# PR-68 — Attributs de l'écriture issus des épreuves CARE et Gbego (décision n° 167)

Proposition de la décision n° 173, lot 3 (13/12/2026). Ensemble Ontologie : `EvitementSansExtinctionShape` (L-1),
`AnnuiteSurDetteCreeeShape` (L-3), `VariationAutoDecideeShape` (L-4) ; témoins L1a-c, L3a-c, L4a-c ; épreuves CARE
(`RG_annuite_creee`, `G2_annul_auto`) et Gbego (`C2_ecocond_ext`). Le reclassement de fonction (L-1, même
décision) est dans PR-66.

**Ce que le fichier établit.**
· **Évitement** : une écriture de fonction « évitement » ne porte pas de `D−` ; l'évitement réduit le risque d'une
  dette future, il n'en éteint aucune.
· **Annuité** : une annuité `e ↔ D−` n'est admise que sur une dette **héritée** ; sur une dette **créée** par une
  charge de l'exercice, la même dégradation passerait deux fois en charge (témoin chiffré) ; la dette créée
  s'éteint par `D− ↔ d`, paire de la table, bien formée seulement en écriture duale (raccord à PR-29 §6).
· **Variation intrinsèque** : décidée par le registre du capital ou son interprète, jamais par l'organisation qui
  emploie le capital.

**Ce qu'il n'établit pas.** Les marqueurs d'horizon (E5) et la juste valeur négociée (E3), qui n'affectent aucun
statut, ne sont pas modélisés.
-/

namespace ProfRegPR68

open SondePCEDed ProfRegPR29

/-- Fonction de l'activité (L-1). -/
inductive Fonction where
  | exploitation | preservationPrevention | preservationReparation | evitement | acces | distribution
  deriving DecidableEq, Repr

/-- Une écriture vue par sa fonction et par la présence d'un `D−` sur l'un de ses côtés. -/
structure EcritureFonction where
  fonction   : Fonction
  porteDmoins : Bool
  deriving DecidableEq, Repr

/-- **L-1, évitement** : bien formée si elle n'est pas d'évitement ou ne porte pas de `D−`. -/
def evitementBienForme (x : EcritureFonction) : Bool := !(x.fonction == .evitement && x.porteDmoins)

/-- Origine d'une dette (L-3). -/
inductive Origine where
  | heritee | creee
  deriving DecidableEq, Repr

/-- **L-3, annuité** : une annuité `e ↔ D−` n'est bien formée que sur une dette héritée. -/
def annuiteBienFormee (o : Origine) : Bool := o == .heritee

/-- Qui décide une variation intrinsèque (L-4). -/
inductive Decideur where
  | registreDuCapital | interprete | organisation
  deriving DecidableEq, Repr

/-- **L-4** : bien formée si elle n'est pas décidée par l'organisation qui emploie le capital. -/
def variationBienFormee (d : Decideur) : Bool := d != .organisation

/-! ## 1. Évitement -/

/-- **Une écriture d'évitement qui éteint une dette est refusée** ; la même fonction sans `D−` est admise, et un
    `D−` sous une autre fonction aussi (témoin discriminant). -/
theorem evitement_sans_extinction :
    evitementBienForme ⟨.evitement, true⟩ = false
  ∧ evitementBienForme ⟨.evitement, false⟩ = true
  ∧ evitementBienForme ⟨.preservationReparation, true⟩ = true := by
  decide

/-! ## 2. Annuité sur dette créée -/

-- **Double imputation** (témoin chiffré ; exemple, hors décompte) : une dégradation `x` passée en charge à sa
-- création (`e ↔ D+`), puis « amortie » par une annuité `e ↔ D−`, compte deux fois en charge.
example (x : Nat) (hx : 0 < x) :
    x + x ≠ x := by
  omega

/-- **L'annuité n'est admise que sur une dette héritée** (témoin discriminant). -/
theorem annuite_temoin_discriminant :
    annuiteBienFormee .heritee = true ∧ annuiteBienFormee .creee = false := by
  decide

/-- **La dette créée s'éteint par `D− ↔ d` en écriture duale** : la paire est dans la table, et elle n'est bien
    formée qu'avec le créancier nommé et l'effort inscrit chez lui (PR-29 §6, décision n° 104). -/
theorem la_dette_creee_s_eteint_par_la_duale :
    admisPaire1112b Prim.D⁻ [Prim.d°] = true
  ∧ bienFormeeDmoinsD ⟨true, true⟩ = true
  ∧ bienFormeeDmoinsD ⟨false, false⟩ = false := by
  decide

/-! ## 3. Variation intrinsèque -/

/-- **Une variation auto-décidée est refusée** ; décidée par le registre ou son interprète, elle est admise. -/
theorem variation_auto_decidee_refusee :
    variationBienFormee .organisation = false
  ∧ variationBienFormee .registreDuCapital = true
  ∧ variationBienFormee .interprete = true := by
  decide

end ProfRegPR68
