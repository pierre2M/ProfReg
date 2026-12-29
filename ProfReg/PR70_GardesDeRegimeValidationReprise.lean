import ProfReg.PR64_PointsDeDonnee
/-!
# PR-70 — Trois refus plus anciens de l'ontologie : garde de régime, validation humaine, ligne reprise

Décision n° 173, lot 5 (13/12/2026). Ensemble Ontologie : `GardeRegimeShape` (décision E-2 ; §8.4bis, §8.4ter),
`ValidationHumaineShape` (R-INCAPACITE-LLM-VALIDER, NT-ARCH §8.1.1), `LigneRepriseShape` (v0.4, test RATP).

**Instruction du lot 5** (inventaire de la décision n° 173) : ces trois refus n'avaient pas de contrepartie dans
ProfReg, ou seulement une contrepartie partielle — PR-64 refuse un **point** d'un référentiel non choisi
(`referentiel_non_choisi_refuse`), mais rien ne refusait la traduction d'une **écriture** dans un régime que le
titulaire n'a pas choisi. Les trois autres refus du lot 5 sont traités ailleurs : la consommation sans bénéficiaire
dans PR-66 §4, la cession d'une chose irréversible dans PR-67 §4 ; l'interdit absolu au niveau critique a déjà sa
contrepartie (`V4c.critique_released_by_porteur`, avec R-INTERDIT-ABSOLU dans `BaseCategories`), il n'est pas
redoublé.

**Ce que le fichier établit.**
· **Garde de régime** : une traduction n'est admise que dans un régime que le titulaire du registre a choisi ; un
  registre de milieu ou de collectif n'en choisit aucun ; seule une traduction d'ancrage passe outre. Raccord à PR-64 :
  la même garde, pour les points, y est déjà démontrée.
· **Validation humaine** : une écriture d'usage 3 n'est opposable qu'avec un validateur nominatif **et** une date.
· **Ligne reprise** : inscrite dans un registre, un seul ; inscrite dans deux, elle serait agrégée deux fois par deux
  points qui respectent chacun CONV-14 (témoin chiffré).

**Ce qu'il n'établit pas.** La nature du titulaire est un type local à trois valeurs ; son raccord typé à
`ProfRegPR37.NatureTitulaire` (milieu, collectif humain) et à `ProfRegPR63.JournalEtendu` (organisation) est fait dans
**PR-71** (décision n° 174). `[CHANGEMENT DE BASE TRACÉ — n° 174 : la version n° 173 de cet en-tête disait le raccord
impossible faute de Mathlib ; erreur de l'instructeur, PR-37 et PR-63 n'importent pas Mathlib]`
-/

namespace ProfRegPR70

open ProfRegPR64

/-! ## 1. Garde de régime (décision E-2) -/

/-- La nature du titulaire d'un registre : une organisation (journal étendu, comptabilité tenue) choisit ses régimes ;
    un milieu ou un collectif n'en choisit aucun. -/
inductive NatureRegistre where
  | organisation | milieu | collectif
  deriving DecidableEq, Repr

/-- Un registre vu par la garde : sa nature et les régimes choisis (codes). -/
structure RegistreR where
  nature  : NatureRegistre
  regimes : List Nat
  deriving DecidableEq, Repr

/-- Bien formé : un registre de milieu ou de collectif ne déclare aucun régime. -/
def registreBienForme (R : RegistreR) : Bool := R.nature == .organisation || R.regimes.isEmpty

/-- **Garde de régime** : une traduction dans le régime `r` est admise si le titulaire l'a choisi, ou si c'est une
    traduction d'ancrage. -/
def traductionAdmise (R : RegistreR) (r : Nat) (ancrage : Bool) : Bool := ancrage || R.regimes.contains r

/-- **Un registre de milieu bien formé n'admet aucune traduction hors ancrage**, quel que soit le régime. -/
theorem le_milieu_n_admet_que_l_ancrage (R : RegistreR) (h : R.nature = .milieu) (hb : registreBienForme R = true)
    (r : Nat) : traductionAdmise R r false = false := by
  simp [registreBienForme, h] at hb
  simp [traductionAdmise, hb]

/-- **Témoins** : une organisation qui a choisi le PCG (1) et CARE (2) traduit en CARE, non en IFRS (3) ; un milieu ne
    traduit qu'en ancrage. -/
theorem garde_de_regime_temoins :
    traductionAdmise ⟨.organisation, [1, 2]⟩ 2 false = true
  ∧ traductionAdmise ⟨.organisation, [1, 2]⟩ 3 false = false
  ∧ traductionAdmise ⟨.milieu, []⟩ 2 false = false
  ∧ traductionAdmise ⟨.milieu, []⟩ 2 true = true
  ∧ registreBienForme ⟨.collectif, [2]⟩ = false := by
  decide

/-- **Raccord à PR-64** : la même garde, pour un point de donnée, y est un refus démontré (le référentiel non choisi).
    Les deux gardes ensemble couvrent les deux modes de traduction de NT-ARCH §8.4 (ligne à ligne, agrégatif). -/
theorem la_garde_couvre_les_deux_modes (R : RegistreP) (p : Point) (h : referentielChoisi R p = false) :
    bienForme R p = false ∧ traductionAdmise ⟨.organisation, [1]⟩ 3 false = false :=
  ⟨referentiel_non_choisi_refuse R p h, by decide⟩

/-! ## 2. Validation humaine (R-INCAPACITE-LLM-VALIDER) -/

/-- Les usages d'une écriture typée (NT-ARCH §8.1.1). -/
inductive Usage where
  | usage1 | usage2 | usage3
  deriving DecidableEq, Repr

/-- Une validation : validateur nominatif et date (codes), chacun déclaré ou non. -/
structure Validation where
  validateur : Option Nat
  date       : Option Nat
  deriving DecidableEq, Repr

/-- **Opposable** : une écriture d'usage 3 exige un validateur nominatif et une date ; les autres usages ne l'exigent
    pas. -/
def opposable (u : Usage) (v : Validation) : Bool := u != .usage3 || (v.validateur.isSome && v.date.isSome)

/-- **Sans validateur nominatif daté, une écriture d'usage 3 n'est pas opposable** — quel que soit l'auteur du typage. -/
theorem usage3_exige_une_validation_nominative_datee (v : Validation) (h : v.validateur = none ∨ v.date = none) :
    opposable .usage3 v = false := by
  rcases h with h | h <;> simp [opposable, h]

/-- **Témoin discriminant** (R-7) : chacune des deux déclarations est requise ; l'usage 1 n'est pas concerné. -/
theorem PR70_validation_temoin_discriminant :
    opposable .usage3 ⟨some 7, some 20261213⟩ = true
  ∧ opposable .usage3 ⟨some 7, none⟩ = false
  ∧ opposable .usage3 ⟨none, some 20261213⟩ = false
  ∧ opposable .usage1 ⟨none, none⟩ = true := by
  decide

/-! ## 3. Ligne reprise : un registre, un seul -/

/-- Le nombre de registres où la ligne `i` est inscrite. -/
def inscriptions (Rs : List RegistreP) (i : Nat) : Nat := (Rs.filter (fun R => estLigne R i)).length

/-- **Bien formée** : la ligne reprise est inscrite dans un registre, un seul. -/
def repriseBienFormee (Rs : List RegistreP) (i : Nat) : Bool := inscriptions Rs i == 1

/-- Deux registres qui portent la même ligne 10 (codes : titulaires 1 et 2, référentiel 5). -/
def registreA : RegistreP := ⟨1, none, [5], [⟨10, false, [1]⟩]⟩
def registreB : RegistreP := ⟨2, none, [5], [⟨10, false, [1]⟩]⟩
def pointSur (k : Nat) : Point := ⟨k, 5, .flux, none, none, [10]⟩

/-- **Inscrite deux fois, la ligne est agrégée deux fois** : chaque point est bien formé pour son registre (CONV-14 est
    respectée registre par registre), et pourtant la même ligne entre dans deux agrégats. La règle « un registre, un
    seul » ferme ce que la garde de PR-64 ne voit pas. -/
theorem double_inscription_double_agregation :
    repriseBienFormee [registreA, registreB] 10 = false
  ∧ bienForme registreA (pointSur 1) = true
  ∧ bienForme registreB (pointSur 2) = true
  ∧ ([pointSur 1, pointSur 2].filter (fun p => p.lignes.contains 10)).length = 2 := by
  decide

/-- **Témoin discriminant** (R-7) : une seule inscription est bien formée. -/
theorem reprise_temoin_discriminant :
    repriseBienFormee [registreA] 10 = true ∧ repriseBienFormee [registreA, registreB] 10 = false := by
  decide

end ProfRegPR70
