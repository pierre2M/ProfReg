import ProfReg.Primitives
/-!
# PR-74 — Phases de C-ENQUETE : régimes, transitions, relances, corpus en attente, ordre daté, statut de la dette

Instruction n° 180 (`Ontologie_PCEDed/Instruction_Phases_Enquete_2026-12-18.md`, §5 et §7), décisions du porteur du
20/12/2026. Ensemble Ontologie (`Ontologie_PCEDed/`, v0.14) : `mrc-pced.ttl` §30 et `mrc-pced-shapes.ttl` §31
(`OuverturePhaseShape`, `OrdreInventaireNonInstruitShape`, `HabitabiliteNonAttesteeShape`,
`EcritureCorpusNonConsentiShape`, `StatutPhaseEcritureShape`, `StatutPhaseOuvertureShape`) ; témoins n° 180 (OP, OPT,
OPR, OPQ, OPD, OPI, MH, MHN, CE, SN, OPS) ; épreuve des phases sur SKCP (`test_SKCP_phases/`). Table des phases :
NT-ARCH §B.2quater.

**Ce que le fichier établit.**
· **Phases et régimes (D-E2).** Un régime d'inscription n'ouvre jamais une phase ; DELIBERATION en régime et
  DELIBERATION en phase sont deux valeurs distinctes.
· **Transitions (D-E1 a, décisions 1 et 2).** La convention suit toujours la délibération ; après la convention,
  seules la recherche-intervention (mise en œuvre, ex-MISE_EN_ŒUVRE) et la délibération (reprise) sont admises.
  La boucle de Dewey (enquête → délibération → convention → recherche-intervention → délibération) est une trace
  valide.
· **Relances (décision ii).** Un constat relance la recherche-intervention et rien d'autre ; une qualité d'enquête
  insuffisante relance l'enquête, tenue en régime ENQUETE_COLLECTIVE, absents invités ; aucune relance n'ouvre
  directement la délibération ni la convention.
· **Corpus (décision iii).** Une écriture issue d'un corpus bloqué est en attente, jamais refusée de ce fait ni
  admise ; la levée du blocage rend son verdict propre ; une écriture refusée pour une autre raison le reste.
· **Ordre daté (décision iv).** Un inventaire daté après la délibération la fait refuser ; le même jour est admis ;
  une date manquante ne refuse pas, elle marque.
· **Habitabilité (décision v).** Un intervalle sans seuil ou sans attestant ne compte pas : sans eux,
  MILIEU_DEGRADE_PERSISTANT ne se lève pas.
· **Statut de la dette (décision 6).** Ouvrir une phase INVENTAIRE ou DELIBERATION sur une dette non attribuée la fait
  passer EN_DELIBERATION ; ce passage reste compatible avec V4 : le niveau CRITIQUE demeure fermé
  (`cascade_deliberation_before_critique`), le niveau DELIBERATION ouvert.

**Ce qu'il n'établit pas.** Les dates sont des entiers (jours), non des dates calendaires ; la recevabilité d'un
constat est celle de PR-57, l'inventaire non vide celui de PR-4 et PR-51, non redoublés ; la justesse des phases
(une enquête bien conduite) reste hors du modèle : le fichier établit la **forme** des règles.
Lean 4 pur, sans Mathlib ; seul import : `ProfReg.Primitives`. Porteur : Pierre Musseau. Écrit le 20 décembre 2026.
-/

namespace ProfRegPR74

open ProfReg

/-! ## 1. Phases et régimes (D-E2) -/

inductive Phase where
  | enquete | inventaire | rechercheIntervention | revisionConceptuelle | revisionProximateUltimate
  | representationProspective | deliberation | convention
  deriving DecidableEq, Repr

inductive Regime where
  | autogouvernance | enqueteObservationnelle | enqueteCollective | deliberation
  deriving DecidableEq, Repr

/-- Ce qu'une ouverture inscrit dans la case « phase » : une phase, ou (à tort) un régime. -/
inductive Etiquette where
  | phase (p : Phase)
  | regime (r : Regime)
  deriving DecidableEq, Repr

/-- `OuverturePhaseShape` : seule une phase s'ouvre. -/
def ouvrable : Etiquette → Bool
  | .phase _ => true
  | .regime _ => false

/-- **Un régime n'est jamais une phase** (témoin `OP2`). -/
theorem un_regime_n_ouvre_jamais_une_phase (r : Regime) : ouvrable (.regime r) = false := rfl

/-- **DELIBERATION — témoin discriminant** (R-7) : le même mot, en phase, s'ouvre ; en régime, non. -/
theorem deliberation_phase_ou_regime_temoin_discriminant :
    ouvrable (.phase .deliberation) = true ∧ ouvrable (.regime .deliberation) = false
  ∧ Etiquette.phase .deliberation ≠ Etiquette.regime .deliberation := by
  decide

/-! ## 2. Transitions (D-E1 a ; décisions 1 et 2) -/

/-- La phase `q` peut-elle suivre la phase `p` ? Seules les deux règles de la table sont des gardes : la
    convention suit la délibération ; la convention est suivie de la recherche-intervention ou de la délibération. -/
def successeurAdmis (p q : Phase) : Bool :=
  if q == .convention then p == .deliberation
  else if p == .convention then (q == .rechercheIntervention || q == .deliberation)
  else true

/-- Une trace de phases est valide si chaque passage est admis. -/
def traceValide : List Phase → Bool
  | a :: b :: r => successeurAdmis a b && traceValide (b :: r)
  | _ => true

/-- **La convention suit la délibération, et elle seule** (témoins `OPT1`, `OPT2`). -/
theorem convention_suit_la_deliberation (p : Phase) :
    successeurAdmis p .convention = true ↔ p = .deliberation := by
  cases p <;> decide

/-- **Après la convention : mise en œuvre ou reprise** (témoins `OPT3`, `OPT4`, `OPT5`). -/
theorem apres_la_convention (q : Phase) :
    successeurAdmis .convention q = true ↔ q = .rechercheIntervention ∨ q = .deliberation := by
  cases q <;> decide

/-- **Aucune convention sans délibération** dans une trace valide : la phase qui précède une convention est une
    délibération (« aucune conclusion par exécution automatique », NT-ARCH F9-F10.3). -/
theorem aucune_convention_sans_deliberation (a : Phase) (r : List Phase)
    (h : traceValide (a :: .convention :: r) = true) : a = .deliberation := by
  simp only [traceValide, Bool.and_eq_true] at h
  exact (convention_suit_la_deliberation a).mp h.1

/-- **La boucle de Dewey — témoin discriminant** (R-7) : la trace qui met en œuvre la convention puis délibère de
    nouveau est valide ; sauter la délibération, ou passer de la convention à l'inventaire, ne l'est pas. -/
theorem boucle_de_dewey_temoin_discriminant :
    traceValide [.enquete, .deliberation, .convention, .rechercheIntervention, .deliberation, .convention] = true
  ∧ traceValide [.enquete, .convention] = false
  ∧ traceValide [.deliberation, .convention, .inventaire] = false := by
  decide

/-! ## 3. Relances (décision ii ; NT-ARCH §B.2ter.3, F9-F10.3) -/

inductive Declencheur where
  | constat              -- constat recevable CONTRAIRE ou À QUALIFIER (PR-57)
  | qualiteInsuffisante  -- enqueteinsatisfaisante, formalismedeliberatif
  | autre
  deriving DecidableEq, Repr

/-- Forme d'une relance : phase ouverte, régime de tenue, absents invités. -/
def relanceBienFormee (d : Declencheur) (p : Phase) (r : Option Regime) (absents : Bool) : Bool :=
  match d with
  | .constat => p == .rechercheIntervention
  | .qualiteInsuffisante => p == .enquete && r == some .enqueteCollective && absents
  | .autre => true

/-- **Un constat relance la recherche-intervention, et rien d'autre** (témoins `OP5`, `OPR1`). -/
theorem le_constat_relance_la_recherche_intervention (p : Phase) (r : Option Regime) (a : Bool) :
    relanceBienFormee .constat p r a = true ↔ p = .rechercheIntervention := by
  cases p <;> simp [relanceBienFormee]

/-- **Une enquête insuffisante relance l'enquête, en régime ENQUETE_COLLECTIVE, absents invités**
    (ex-ENQUETECOLLECTIVE ; témoins `OPQ1` à `OPQ3`). -/
theorem la_qualite_insuffisante_relance_l_enquete_collective (p : Phase) (r : Option Regime) (a : Bool) :
    relanceBienFormee .qualiteInsuffisante p r a = true ↔ p = .enquete ∧ r = some .enqueteCollective ∧ a = true := by
  cases p <;> cases r <;> cases a <;> simp [relanceBienFormee]

/-- **Aucune relance ne tranche** : une relance bien formée n'ouvre ni la délibération ni la convention. -/
theorem aucune_relance_ne_tranche (d : Declencheur) (r : Option Regime) (a : Bool) (hd : d ≠ .autre) :
    relanceBienFormee d .deliberation r a = false ∧ relanceBienFormee d .convention r a = false := by
  cases d <;> simp_all [relanceBienFormee]

/-! ## 4. Écritures d'un corpus non consenti (décision iii ; PR-55, PR-56) -/

inductive Verdict where
  | admise | enAttente | refusee
  deriving DecidableEq, Repr

/-- Le verdict d'une écriture issue d'un corpus : son verdict propre `v`, suspendu tant que le corpus est bloqué. -/
def verdictCorpus (bloque : Bool) (v : Verdict) : Verdict :=
  if bloque then (if v == .refusee then .refusee else .enAttente) else v

/-- **Un corpus bloqué met en attente, il ne refuse pas** (PR-55 : l'absence n'est jamais un verrou). -/
theorem le_corpus_bloque_ne_refuse_pas (v : Verdict) (h : v ≠ .refusee) : verdictCorpus true v = .enAttente := by
  cases v <;> simp_all [verdictCorpus]

/-- **Ni n'admet** : tant que le corpus est bloqué, aucune écriture qui en est issue n'est admise. -/
theorem rien_d_admis_tant_que_le_corpus_est_bloque (v : Verdict) : verdictCorpus true v ≠ .admise := by
  cases v <;> simp [verdictCorpus]

/-- **La levée rend le verdict propre** (consentement obtenu après coup ou représentation des absents). -/
theorem la_levee_rend_le_verdict_propre (v : Verdict) : verdictCorpus false v = v := rfl

/-- **Garde** : une écriture refusée pour une autre raison reste refusée, bloquée ou non. -/
theorem PR74_une_ecriture_refusee_reste_refusee (b : Bool) : verdictCorpus b .refusee = .refusee := by
  cases b <;> rfl

/-- **Corpus — témoin discriminant** (R-7 ; témoins `CE1`, `CE2`) : même écriture admissible ; le blocage seul
    sépare admise de en attente. -/
theorem corpus_temoin_discriminant :
    verdictCorpus false .admise = .admise ∧ verdictCorpus true .admise = .enAttente := by
  decide

/-! ## 5. Ordre daté de l'inventaire (décision iv ; PR-51) -/

/-- Verdict d'une délibération sur un objet qui requiert l'inventaire : inventaire non vide présent (PR-4, PR-51),
    puis ordre des dates quand les deux sont connues. -/
def verdictOrdre (inventaireNonVide : Bool) (dInv dDel : Option Nat) : Verdict :=
  if !inventaireNonVide then .refusee
  else match dInv, dDel with
    | some i, some d => if i ≤ d then .admise else .refusee
    | _, _ => .admise

/-- La marque `[ORDRE DE L'INVENTAIRE NON INSTRUIT]`. -/
def ordreNonInstruit (dInv dDel : Option Nat) : Bool :=
  match dInv, dDel with
  | some _, some _ => false
  | _, _ => true

/-- **Un inventaire postérieur à la délibération la fait refuser** (témoin `OPD6`). -/
theorem inventaire_posterieur_refuse (i d : Nat) (h : d < i) : verdictOrdre true (some i) (some d) = .refusee := by
  simp [verdictOrdre, Nat.not_le.mpr h]

/-- **Une date manquante ne refuse pas, elle marque** (non instruit ne vaut pas conforme ; témoin `OPD8`). -/
theorem date_manquante_marque_sans_refuser (dInv dDel : Option Nat) (h : dInv = none ∨ dDel = none) :
    verdictOrdre true dInv dDel = .admise ∧ ordreNonInstruit dInv dDel = true := by
  rcases h with h | h
  · subst h; cases dDel <;> simp [verdictOrdre, ordreNonInstruit]
  · subst h; cases dInv <;> simp [verdictOrdre, ordreNonInstruit]

/-- **Sans inventaire non vide, aucune délibération**, quelles que soient les dates (PR-51). -/
theorem sans_inventaire_aucune_deliberation (dInv dDel : Option Nat) : verdictOrdre false dInv dDel = .refusee := rfl

/-- **Ordre — témoin discriminant** (R-7 ; `OPD1`, `OPD6`, `OPD8`) : avant, le même jour et sans date : admise ;
    après : refusée. -/
theorem ordre_temoin_discriminant :
    verdictOrdre true (some 1) (some 2) = .admise ∧ verdictOrdre true (some 2) (some 2) = .admise
  ∧ verdictOrdre true (some 3) (some 2) = .refusee ∧ verdictOrdre true (some 1) none = .admise := by
  decide

/-! ## 6. Habitabilité mesurée par intervalle (décision v ; PR-4) -/

structure MesureH where
  intervalle : Nat
  degrade : Bool      -- FRAGILE ou INHABITABLE
  seuil : Bool        -- seuil de dégradation déclaré
  attestant : Bool    -- instance qui atteste la mesure
  deriving DecidableEq, Repr

/-- Un intervalle ne compte que dégradé, avec son seuil et son attestant. -/
def compte (m : MesureH) : Bool := m.degrade && m.seuil && m.attestant

/-- MILIEU_DEGRADE_PERSISTANT, **calculé** : deux intervalles distincts qui comptent. -/
def milieuDegradePersistant (ms : List MesureH) : Bool :=
  ms.any (fun a => ms.any (fun b => compte a && compte b && a.intervalle != b.intervalle))

/-- **Sans seuil déclaré, le signal ne se lève pas** (il n'est jamais déclaré : PR-4). -/
theorem sans_seuil_pas_de_milieu_degrade (ms : List MesureH) (h : ∀ m ∈ ms, m.seuil = false) :
    milieuDegradePersistant ms = false := by
  unfold milieuDegradePersistant
  rw [List.any_eq_false]
  intro a ha
  simp [compte, h a ha]

/-- **Sans attestant non plus.** -/
theorem sans_attestant_pas_de_milieu_degrade (ms : List MesureH) (h : ∀ m ∈ ms, m.attestant = false) :
    milieuDegradePersistant ms = false := by
  unfold milieuDegradePersistant
  rw [List.any_eq_false]
  intro a ha
  simp [compte, h a ha]

/-- **Habitabilité — témoin discriminant** (R-7 ; `objDeg`, `objDegNA`, `objUnInt`) : deux intervalles dégradés
    attestés lèvent le signal ; les mêmes sans seuil, ou un seul intervalle dégradé, non. -/
theorem habitabilite_temoin_discriminant :
    milieuDegradePersistant [⟨1, true, true, true⟩, ⟨2, true, true, true⟩] = true
  ∧ milieuDegradePersistant [⟨1, true, false, false⟩, ⟨2, true, true, false⟩] = false
  ∧ milieuDegradePersistant [⟨1, true, true, true⟩, ⟨2, false, true, true⟩] = false := by
  decide

/-! ## 7. Statut de la dette et phases (décision 6 ; Primitives, V4) -/

def ouvreLaDeliberation (p : Phase) : Bool := p == .inventaire || p == .deliberation

/-- Ouvrir une phase INVENTAIRE ou DELIBERATION sur une dette non attribuée la fait passer EN_DELIBERATION. -/
def statutApresOuverture (s : StatutDette) (p : Phase) : StatutDette :=
  if ouvreLaDeliberation p && s == .nonAttribuee then .enDeliberation else s

/-- `StatutPhaseEcritureShape` : EN_DELIBERATION suppose une phase ouverte. -/
def statutCoherent (s : StatutDette) (phaseOuverte : Bool) : Bool := s != .enDeliberation || phaseOuverte

/-- **Ouvrir l'inventaire ou la délibération fait passer la dette EN_DELIBERATION** (témoin `OPS1`). -/
theorem l_ouverture_fait_passer_en_deliberation (p : Phase) (h : ouvreLaDeliberation p = true) :
    statutApresOuverture .nonAttribuee p = .enDeliberation := by
  simp [statutApresOuverture, h]

/-- **Les autres phases ne touchent pas le statut.** -/
theorem les_autres_phases_ne_touchent_pas_le_statut (s : StatutDette) (p : Phase) (h : ouvreLaDeliberation p = false) :
    statutApresOuverture s p = s := by
  simp [statutApresOuverture, h]

/-- **Compatibilité avec V4** : après l'ouverture, une dette non attribuée reste interdite de niveau CRITIQUE
    (`cascade_deliberation_before_critique`) et garde le niveau DELIBERATION ouvert (`nonattribuee_force_deliberation`) :
    le lien ne libère rien que V4 ferme. -/
theorem le_lien_respecte_V4 (p : Phase) :
    ¬ transition_valide (statutApresOuverture .nonAttribuee p) .critique
  ∧ transition_valide (statutApresOuverture .nonAttribuee p) .deliberation := by
  unfold statutApresOuverture
  cases h : ouvreLaDeliberation p <;> simp [transition_valide]

/-- **Statut — témoin discriminant** (R-7 ; `SN2`, `SN3`) : EN_DELIBERATION avec une phase ouverte est cohérent,
    sans phase il ne l'est pas ; une dette attribuée n'en demande aucune. -/
theorem PR74_statut_temoin_discriminant :
    statutCoherent .enDeliberation true = true ∧ statutCoherent .enDeliberation false = false
  ∧ statutCoherent .attribuee false = true := by
  decide

/-- Après l'ouverture d'une phase INVENTAIRE ou DELIBERATION, le statut obtenu est cohérent ; une dette non
    attribuée qui n'en ouvre pas reste non attribuée, donc cohérente sans phase. -/
theorem apres_ouverture_le_statut_est_coherent (p : Phase) :
    statutCoherent (statutApresOuverture .nonAttribuee p) (ouvreLaDeliberation p) = true := by
  unfold statutApresOuverture statutCoherent
  cases h : ouvreLaDeliberation p <;> simp

end ProfRegPR74
