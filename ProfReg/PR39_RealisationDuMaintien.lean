/-
  PR-39 · La réalisation du maintien : attendu, constaté, contesté
  ===============================================================

  Porteur : Pierre Musseau. Écrit le 30 septembre 2026, sur décision D-ED-15.
  Lean 4 pur, sans Mathlib. Importe `ProfReg.PR35_EcritureDuale` et
  `ProfReg.PR23_MouvementDeMaintien`.

  LE PROBLÈME (note du 30/09, point γ)
  ------------------------------------
  PR-23 et PR-37 vérifient qu'un maintien est INSCRIT, et PR-23 §6 calcule la
  dette de préservation (dû − engagé). Rien ne dit si le RÉSULTAT a été
  atteint. Le journal MRC de LFDE 2025 le montre sur le terrain : il inscrit
  des écritures `e → d` dont le `d` est « un résultat attendu pour le
  collectif bénéficiaire », et précise « Il ne faut pas lire ce crédit
  comme […] la preuve que le résultat a été atteint » ; ce `d` est écrit par
  LFDE elle-même.

  LA RÉPONSE (D-ED-15)
  --------------------
  La réalisation est elle-même une ÉCRITURE DUALE : A inscrit l'effort
  engagé (décision n° 210 : A écrit `d`, il déclare avoir répondu au désir
  du collectif ; B écrit `e`, l'effort reçu) ; le résultat n'est CONSTATÉ que s'il est inscrit par L'AUTRE
  titulaire (le titulaire du registre du milieu ou du collectif, par son
  écrivant). Trois états : `attendu` (aucun constat de B), `constate`
  (B constate le résultat), `conteste` (B constate qu'il n'est pas atteint).
  Un constat écrit par A lui-même ne compte pas.

  Ce qui n'est pas constaté NE DÉCHARGE RIEN : tout le dû reste ouvert. Ce qui
  est constaté ramène l'obligation à la dette de préservation (dû − engagé,
  PR-23 §6). Et une obligation non reconduite à l'exercice suivant revient
  à l'état `attendu` — contre la « perte de bouclage » (Vuattoux, chap. 2 :
  un dispositif peut produire des effets pendant deux ans « puis se défaire
  en quelques mois »).

  CE QUE LE FICHIER NE FAIT PAS
  -----------------------------
  · Il ne dit pas COMMENT B constate : le critère de vérification est celui
    que porte le maintien (`critere`, CONV-11) ; il n'est pas évalué ici.
  · Il ne tranche pas un constat contesté : `conteste` est un état inscrit,
    non une décision (voir PR-40 et D-ED-12 pour l'arbitrage par un tiers).

  RÉVISION — L'EXERCICE SE LIT SUR TOUTES SES LIGNES (décision n° 85, 07/12/2026)
  ------------------------------------------------------------------------------
  `etatExercice` lisait la première ligne de l'exercice seulement : une
  contestation inscrite après un constat était ignorée. Il lit désormais toutes
  les lignes de l'exercice, et **la contestation prime** (`lireEtats`).
  `[CONDITION DE RÉFUTATION]` La règle tombe si un cas documenté exige qu'une
  contestation puisse être levée par un constat ultérieur du même titulaire : il
  faudrait alors modéliser l'ordre des lignes.

  RÉVISION — LE TITULAIRE EST LU DANS LA LIGNE (décision n° 84, 07/12/2026)
  ----------------------------------------------------------------------
  Avant révision, `etat l b` recevait l'autre titulaire `b` en paramètre libre :
  la règle « un constat écrit par A lui-même ne compte pas » dépendait de
  l'appelant (`etat autoConstat entreprise` rendait `.constate`). Le titulaire
  attendu est désormais **dérivé de la ligne**.

  Lecture des champs de CONV-11 (décision n° 84) : le `porteur` est le
  **déclarant** de l'inscription — normalement l'apporteur de l'effort ; la
  `contrepartie` est **celle envers qui le maintien est dû**. Le constat vaut
  donc s'il est inscrit par la contrepartie, titulaire de son propre registre :
  `titulaireAttendu l := l.maintien.contrepartie` — et non par le titulaire du
  registre nommé, qui peut être celui de l'apporteur (décision du porteur du
  8 septembre 2026, citée en PR-23 §4 : A inscrit sa dette « dans son
  registre de communalité ») ; `le_registre_nomme_ne_fait_pas_le_titulaire`.

  `[CHOIX DE MODÉLISATION — DÉCLARÉ]` Une entité est identifiée au titulaire de
  son registre : c'est la convention de `ProfRegPR43.DesignationControle`
  (« un registre (identifié par son titulaire) »). Si un registre devait être
  distingué de son titulaire, `titulaireAttendu` deviendrait une table.

  `[LACUNE DÉPLACÉE, NON FERMÉE]` La dérivation ferme le paramètre libre ;
  elle ne ferme pas le cas où le déclarant est lui-même la contrepartie. Ce
  cas est exhibé (`sans_titulaires_distincts_l_auto_constat_vaut`) ; la garde
  générale (`l_auto_constat_ne_vaut_jamais`) exige `titulairesDistincts`.

  Reprend, sur cette lecture des champs, le projet de patch « titulaire dérivé
  de la ligne » (table de fidélité, écart 39.1).
-/

import ProfReg.PR35_EcritureDuale
import ProfReg.PR23_MouvementDeMaintien

namespace ProfRegPR39

open ProfRegPR35 (Entite)
open ProfRegPR23 (MaintienCONV11 Situation)

/-! ## 1. Le constat et l'état du résultat -/

inductive EtatResultat where
  | attendu    -- aucun constat de l'autre titulaire
  | constate   -- l'autre titulaire constate que le résultat est atteint
  | conteste   -- l'autre titulaire constate qu'il ne l'est pas
  deriving DecidableEq, Repr

/-- Un constat : qui l'inscrit, et ce qu'il constate. -/
structure Constat where
  parTitulaire : Entite
  atteint   : Bool
  deriving DecidableEq, Repr

/-- Une ligne de réalisation, pour un exercice : le maintien (six éléments de
    CONV-11, dû et engagé) et, le cas échéant, un constat. -/
structure LigneRealisation where
  exercice : Nat
  maintien : MaintienCONV11 Entite Entite Nat
  constat  : Option Constat

/-- **Le titulaire attendu du constat, dérivé de la ligne** : la contrepartie,
    celle envers qui le maintien est dû. Aucun appelant ne le choisit. -/
def titulaireAttendu (l : LigneRealisation) : Entite := l.maintien.contrepartie

/-- **L'état du résultat, lu depuis le titulaire attendu.** Un constat écrit
    par un autre que `titulaireAttendu l` — en particulier par le déclarant qui
    a fait l'effort — ne compte pas. -/
def etat (l : LigneRealisation) : EtatResultat :=
  match l.constat with
  | none   => .attendu
  | some c =>
    if c.parTitulaire == titulaireAttendu l then (if c.atteint then .constate else .conteste)
    else .attendu

/-- **Ce qui reste ouvert.** Non constaté : tout le dû. Constaté : la dette
    de préservation (dû − engagé), calculée par PR-23 §6. -/
def resteOuvert (l : LigneRealisation) : Nat :=
  match etat l with
  | .constate => l.maintien.solde
  | _         => l.maintien.situation.du

/-! ## 2. Ce qui se démontre -/

/-- **Sans constat, rien n'est déchargé** : tout le dû reste ouvert, quel que
    soit ce qui a été engagé. -/
theorem sans_constat_rien_n_est_decharge (l : LigneRealisation)
    (h : etat l ≠ .constate) : resteOuvert l = l.maintien.situation.du := by
  unfold resteOuvert
  cases he : etat l <;> simp_all

/-- **Le constat ramène l'obligation à la dette de préservation.** -/
theorem le_constat_ramene_a_la_dette_de_preservation (l : LigneRealisation)
    (h : etat l = .constate) : resteOuvert l = l.maintien.solde := by
  unfold resteOuvert; rw [h]

/-- **Caractérisation du constat.** Une ligne est constatée si et seulement
    si son constat est inscrit par le titulaire attendu et affirme l'atteinte.
    Forme générale de D-ED-15 ; elle ne dépend d'aucun choix d'appelant. -/
theorem constate_ssi_constat_du_titulaire (l : LigneRealisation) :
    etat l = .constate ↔
      ∃ c, l.constat = some c ∧ c.parTitulaire = titulaireAttendu l ∧ c.atteint = true := by
  unfold etat
  cases hc : l.constat with
  | none =>
    constructor
    · intro h; cases h
    · intro ⟨_, h, _⟩; cases h
  | some c =>
    cases hb : (c.parTitulaire == titulaireAttendu l) with
    | false =>
      constructor
      · intro h; simp only [hb] at h; cases h
      · intro ⟨c', h, hp, _⟩
        cases h
        have h2 : (c.parTitulaire == titulaireAttendu l) = true := decide_eq_true hp
        rw [hb] at h2; cases h2
    | true =>
      cases ha : c.atteint with
      | false =>
        constructor
        · intro h; simp only [hb, ha] at h; cases h
        · intro ⟨c', h, _, ha'⟩
          cases h
          exact absurd ha' (by rw [ha]; exact Bool.false_ne_true)
      | true =>
        constructor
        · intro _; exact ⟨c, rfl, of_decide_eq_true hb, ha⟩
        · intro _; simp only [hb, ha, if_true]

/-- **Seul le titulaire attendu constate.** Tout constat inscrit par une autre
    entité laisse le résultat `attendu`, quel que soit son contenu. -/
theorem seul_le_titulaire_attendu_constate (l : LigneRealisation) (c : Constat)
    (hc : l.constat = some c) (hp : c.parTitulaire ≠ titulaireAttendu l) :
    etat l = .attendu := by
  -- `decide_eq_false` plutôt que `beq_iff_eq` : ce dernier introduit `Quot.sound`.
  have hb : (c.parTitulaire == titulaireAttendu l) = false := decide_eq_false hp
  unfold etat; rw [hc]; simp only [hb, Bool.false_eq_true, if_false]

/-- Le déclarant (`porteur`, normalement l'apporteur de l'effort) n'est pas
    la contrepartie envers qui le maintien est dû. -/
def titulairesDistincts (l : LigneRealisation) : Prop :=
  l.maintien.porteur ≠ titulaireAttendu l

/-- **PR-39 (2), forme générale — l'auto-constat ne vaut jamais**, dès que le
    déclarant n'est pas la contrepartie : rien n'est déchargé. -/
theorem l_auto_constat_ne_vaut_jamais (l : LigneRealisation) (c : Constat)
    (hc : l.constat = some c) (ha : c.parTitulaire = l.maintien.porteur)
    (hd : titulairesDistincts l) :
    etat l = .attendu ∧ resteOuvert l = l.maintien.situation.du := by
  have he : etat l = .attendu :=
    seul_le_titulaire_attendu_constate l c hc (by rw [ha]; exact hd)
  exact ⟨he, sans_constat_rien_n_est_decharge l (by rw [he]; decide)⟩

/-! ## 3. Instance : l'entreprise et la rivière, puis LFDE -/

def entreprise : Entite := 2
def riviere    : Entite := 10
def collectifRiverain : Entite := 13

/-- Le maintien de l'entreprise envers la rivière (décision n° 84) : déclaré
    par l'entreprise (`porteur`), dû à la rivière (`contrepartie`), inscrit au
    registre de la rivière. -/
def maintienR : MaintienCONV11 Entite Entite Nat :=
  ⟨entreprise, riviere, riviere, ⟨100, 60⟩, 2030, 1⟩

/-- L'effort seul : aucun constat. -/
def effortSeul : LigneRealisation := ⟨2026, maintienR, none⟩
/-- Le constat inscrit par la rivière, contrepartie et titulaire de son
    registre, par son écrivant, le collectif riverain : résultat atteint. -/
def constatRiverain : LigneRealisation := ⟨2026, maintienR, some ⟨riviere, true⟩⟩
/-- Le « constat » inscrit par l'entreprise elle-même. -/
def autoConstat : LigneRealisation := ⟨2026, maintienR, some ⟨entreprise, true⟩⟩
/-- Le collectif constate que le résultat n'est pas atteint. -/
def constatNegatif : LigneRealisation := ⟨2026, maintienR, some ⟨riviere, false⟩⟩

/-- **PR-39 (1) — attendu n'est pas constaté.** Même maintien, même effort :
    sans constat, 100 restent ouverts ; constaté par l'autre titulaire, 40 (la
    dette de préservation). -/
theorem attendu_n_est_pas_constate :
    etat effortSeul = .attendu ∧ resteOuvert effortSeul = 100
    ∧ etat constatRiverain = .constate ∧ resteOuvert constatRiverain = 40 := by
  decide

/-- **PR-39 (2) — l'auto-constat ne vaut pas.** Un constat inscrit par celui
    qui a fait l'effort laisse le résultat `attendu` : c'est le cas du
    journal LFDE 2025, où le `d` est écrit par LFDE. -/
theorem l_auto_constat_ne_vaut_pas :
    etat autoConstat = .attendu ∧ resteOuvert autoConstat = 100 := by
  decide

/-- **PR-39 (3) — la contestation est inscrite, non effacée.** -/
theorem la_contestation_est_inscrite :
    etat constatNegatif = .conteste ∧ resteOuvert constatNegatif = 100 := by
  decide

/-- `maintienR` satisfait `titulairesDistincts` : l'entreprise n'est pas la
    rivière envers qui le maintien est dû. -/
theorem maintienR_titulaires_distincts : titulairesDistincts effortSeul := by
  unfold titulairesDistincts titulaireAttendu; decide

/-- Le même maintien, dû au collectif riverain. -/
def maintienEnversCollectif : MaintienCONV11 Entite Entite Nat :=
  ⟨entreprise, collectifRiverain, riviere, ⟨100, 60⟩, 2030, 1⟩

/-- **Témoin discriminant** (R-7) de `titulaireAttendu` : le même constat
    `⟨riviere, true⟩` vaut sur une ligne dont la contrepartie est la rivière,
    et ne vaut pas sur une ligne dont la contrepartie est le collectif. Le
    titulaire est donc bien lu dans la ligne. -/
theorem le_titulaire_est_lu_dans_la_ligne :
    etat constatRiverain = .constate
    ∧ etat ⟨2026, maintienEnversCollectif, some ⟨riviere, true⟩⟩ = .attendu := by
  decide

/-- Le même maintien, inscrit dans le registre de communalité de l'entreprise
    (décision du porteur du 8 septembre 2026). -/
def maintienAuRegistreDeA : MaintienCONV11 Entite Entite Nat :=
  ⟨entreprise, riviere, entreprise, ⟨100, 60⟩, 2030, 1⟩

/-- **Le registre nommé ne fait pas le titulaire.** Quand le maintien est
    inscrit dans le registre de l'entreprise, le constat de l'entreprise ne
    vaut toujours pas ; celui de la rivière vaut. -/
theorem le_registre_nomme_ne_fait_pas_le_titulaire :
    etat ⟨2026, maintienAuRegistreDeA, some ⟨entreprise, true⟩⟩ = .attendu
    ∧ etat ⟨2026, maintienAuRegistreDeA, some ⟨riviere, true⟩⟩ = .constate := by
  decide

/-- **La lacune qui reste** (déclarée en en-tête) : si le déclarant est
    lui-même la contrepartie, son constat vaut. La dérivation du titulaire ne
    ferme pas ce cas ; seule la condition `titulairesDistincts` le ferme. -/
theorem sans_titulaires_distincts_l_auto_constat_vaut :
    ∃ l : LigneRealisation, ¬ titulairesDistincts l
      ∧ (∃ c, l.constat = some c ∧ c.parTitulaire = l.maintien.porteur)
      ∧ etat l = .constate :=
  ⟨⟨2026, ⟨entreprise, entreprise, entreprise, ⟨100, 60⟩, 2030, 1⟩,
     some ⟨entreprise, true⟩⟩,
   fun h => h rfl, ⟨⟨entreprise, true⟩, rfl, rfl⟩, by decide⟩

/-! ## 4. La reconduction — contre la perte de bouclage -/

/-- Lecture d'un ensemble d'états inscrits pour un même exercice : **la
    contestation prime** (décision n° 85) ; à défaut, un constat vaut ; à défaut,
    `attendu`. L'ordre des lignes n'intervient pas. -/
def lireEtats (es : List EtatResultat) : EtatResultat :=
  if es.any (fun e => e == EtatResultat.conteste) then EtatResultat.conteste
  else if es.any (fun e => e == EtatResultat.constate) then EtatResultat.constate
  else EtatResultat.attendu

/-- L'état d'une obligation pour un exercice donné, lu sur **toutes** les lignes
    de cet exercice (décision n° 85 : une contestation inscrite après un constat
    n'est plus ignorée) ; sans ligne pour cet exercice, `attendu`. -/
def etatExercice (ls : List LigneRealisation) (n : Nat) : EtatResultat :=
  lireEtats ((ls.filter (fun l => l.exercice == n)).map etat)

/-- **PR-39 (4) — ce qui n'est pas reconduit revient en attente.** Constaté
    en 2026, l'état de 2027 est `attendu` si aucune ligne n'est inscrite pour
    2027 : un constat ne vaut que pour son exercice. -/
theorem non_reconduit_revient_en_attente :
    etatExercice [constatRiverain] 2026 = .constate
    ∧ etatExercice [constatRiverain] 2027 = .attendu := by
  decide

/-- **PR-39 (4), forme générale — sans ligne pour l'exercice, `attendu`.**
    Quelles que soient les lignes des autres exercices (décision n° 85). -/
theorem sans_ligne_pour_l_exercice_attendu (ls : List LigneRealisation) (n : Nat)
    (h : ls.filter (fun l => l.exercice == n) = []) :
    etatExercice ls n = .attendu := by
  unfold etatExercice; rw [h]; decide

/-- **La contestation prime sur le constat**, forme générale : dès qu'un état
    lu est `conteste`, l'exercice est `conteste` (décision n° 85). -/
theorem la_contestation_prime_sur_le_constat (es : List EtatResultat)
    (h : es.any (fun e => e == EtatResultat.conteste) = true) :
    lireEtats es = .conteste := by
  unfold lireEtats; rw [if_pos h]

/-- **Témoin** : constat et contestation de la rivière pour le même exercice,
    dans les deux ordres — l'exercice est contesté ; le constat seul vaut. -/
theorem la_contestation_prime :
    etatExercice [constatRiverain, constatNegatif] 2026 = .conteste
    ∧ etatExercice [constatNegatif, constatRiverain] 2026 = .conteste
    ∧ etatExercice [constatRiverain] 2026 = .constate := by
  decide

/-- **Témoin discriminant** (R-7) de `etat` : les trois valeurs sont
    atteintes. -/
theorem etat_temoin_discriminant :
    etat effortSeul = .attendu
    ∧ etat constatRiverain = .constate
    ∧ etat constatNegatif = .conteste := by
  decide


/-! ## Anciens noms (décision E-6b, 09/12/2026) — alias dépréciés

  « Teneur » sort du vocabulaire du set (décision V-a, fichier d'état n° 109) : il désignait le
  titulaire du registre (l'entité dont c'est le registre, partie à la relation). Les anciens noms
  restent utilisables le temps du report dans le set et dans mrc-script ; ce sont des `def`, hors
  du décompte d'audit (qui ne compte que `theorem` et `lemma`). -/

@[deprecated Constat.parTitulaire (since := "2026-12-09")]
def Constat.parTeneur (c : Constat) : Entite := c.parTitulaire

@[deprecated titulaireAttendu (since := "2026-12-09")]
def teneurAttendu := @titulaireAttendu

@[deprecated titulairesDistincts (since := "2026-12-09")]
def teneursDistincts := @titulairesDistincts

@[deprecated seul_le_titulaire_attendu_constate (since := "2026-12-09")]
def seul_le_teneur_attendu_constate := @seul_le_titulaire_attendu_constate

@[deprecated sans_titulaires_distincts_l_auto_constat_vaut (since := "2026-12-09")]
def sans_teneurs_distincts_l_auto_constat_vaut := @sans_titulaires_distincts_l_auto_constat_vaut

@[deprecated le_registre_nomme_ne_fait_pas_le_titulaire (since := "2026-12-09")]
def le_registre_nomme_ne_fait_pas_le_teneur := @le_registre_nomme_ne_fait_pas_le_titulaire

@[deprecated maintienR_titulaires_distincts (since := "2026-12-09")]
def maintienR_teneurs_distincts := @maintienR_titulaires_distincts

@[deprecated le_titulaire_est_lu_dans_la_ligne (since := "2026-12-09")]
def le_teneur_est_lu_dans_la_ligne := @le_titulaire_est_lu_dans_la_ligne

@[deprecated constate_ssi_constat_du_titulaire (since := "2026-12-09")]
def constate_ssi_constat_du_teneur := @constate_ssi_constat_du_titulaire

end ProfRegPR39
