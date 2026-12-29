import ProfReg.PR57_EnqueteEtContrePerformativite
import ProfReg.PR61_Reprenable
import ProfReg.PR74_PhasesDeLEnquete
/-!
# PR-76 — La date de révision d'une règle propre : elle met fin au droit de faire attendre

Décision n° 212 du porteur (28/12/2026) : CONV-21, NT-G6 §2.1sexies, Annexe méthodologique §A.15.18. Ensemble Ontologie : `mrc-pced.ttl`
et `mrc-pced-shapes.ttl` §45 (`DR_…Shape`). Origine : règle 9 de la réponse à « Faut pas pucer », onglet « La règle 9 en détail ».

**La convention.** Une contestation d'une règle propre ne peut attendre que jusqu'à la date de révision que la règle déclare, et si
quelqu'un dans la situation de son auteur a pris part à la règle. La date passée, la règle continue. Une seule contestation, même
écrite avant, oblige alors à l'examiner avec les concernés. Seul un examen qui vaut révision (PR-61) fixe une nouvelle date.

**Ce que le fichier établit : la forme de cette convention.**
· **Faire attendre.** On ne fait attendre que sous trois conditions réunies ; sans date déclarée, personne n'attend ; l'attente a une
  fin ; une date que l'on repousse sans réviser fait attendre toujours (ablation).
· **La date ne décide rien.** Sans contestation, changer toutes les dates ne change aucune réponse. Ni la date ni une contestation ne
  font entrer quelqu'un : une contestation change des refus en attentes, rien d'autre. Un refus fondé sur un autre point tient.
· **Deux sémantiques écartées.** Sous la caducité, la réponse change à la date sans que personne ait décidé. Sous la clause « plus de
  refus après la date », tout le monde entre.
· **Réviser.** Un examen sans les concernés ne repousse pas la date, et aucune suite d'examens irréguliers ne lève une contestation.
  Un examen régulier ferme les contestations qu'il a pu lire, garde la règle ou la change, et rouvre le droit de faire attendre.
· **Le passé.** Une nouvelle version ne change aucune réponse donnée avant elle.
· **Raccords.** PR-57 : ouvrir la phase n'est pas réviser. PR-61 : l'attente porte sur l'examen, jamais sur la saisine. PR-74 : une
  reconduction tacite n'est pas une convention. NT-G10 §4 (4) : là où un absent a été remplacé, la date rouvre d'elle-même.

**Ce qu'il n'établit pas.** Que la convention soit juste ; que la date affichée ait été lue, ou qu'un refusé ait osé écrire ; qu'une
règle ait vraiment été faite avec ceux qu'elle écarte (`represente` est une déclaration, supposée sincère) ; la qualité d'un examen
(NT-G10). Il ne code ni l'aide d'attente due quand attendre ferait un dégât sans retour, ni la correction d'un tort, ni les objectifs
reçus : leur révision relève de l'instance d'objectif (PR-61, décision n° 71-c). `[LIMITE DÉCLARÉE]`

**Choix de modèle, à confirmer par le porteur.** Le jour de la révision compte comme passé. Une contestation écrite le jour d'une
convention est réputée lue. Une demande qui manque à la fois un point à l'examen et un autre reste refusée, sur l'autre. Les accords
continuent pendant l'examen. Dates, personnes, demandes et repères sont des entiers.
-/

namespace ProfRegPR76

/-! ## 1. Une règle propre datée, une contestation -/

/-- Un point d'une règle : son repère dans le texte, et les demandes qui le remplissent. -/
structure Point where
  repere  : Nat
  remplit : Nat → Bool

/-- Une version d'une règle propre, telle qu'une convention l'a posée. -/
structure Version where
  poseeLe   : Nat
  /-- Date de révision déclarée ; `none` : aucune. -/
  reviserLe : Option Nat
  points    : List Point

/-- Ce qu'une contestation vise. Un tort (erreur de fait, juge intéressé, règle mal appliquée) vise la décision ; un désaccord
    vise la règle. -/
inductive Cible where
  | decision | regle
  deriving DecidableEq, Repr

structure Contestation where
  cible      : Cible
  /-- Repère du point contesté. -/
  repere     : Nat
  ecriteLe   : Nat
  /-- Quelqu'un dans la situation de l'auteur a pris part à la règle (déclaré). -/
  represente : Bool
  deriving DecidableEq, Repr

/-- La date est passée, jour dit compris. Sans date déclarée, personne ne peut s'en prévaloir. -/
def datePassee (v : Version) (t : Nat) : Bool :=
  match v.reviserLe with
  | some d => decide (d ≤ t)
  | none   => true

/-! ## 2. Le droit de faire attendre -/

inductive Suite where
  | corriger   -- la décision est reprise, sans attendre
  | examiner   -- la règle est examinée avec les concernés
  | attendre   -- la contestation est écrite ; elle sera lue à la date
  deriving DecidableEq, Repr

/-- La suite due à une contestation, au jour `t`. -/
def suite (v : Version) (t : Nat) (c : Contestation) : Suite :=
  if c.cible = .decision then .corriger
  else if datePassee v t = true ∨ c.represente = false then .examiner
  else .attendre

/-- **On ne fait attendre que sous trois conditions** : la contestation vise la règle ; quelqu'un dans la situation de son auteur a
    pris part à cette règle ; une date de révision est déclarée et n'est pas passée. -/
theorem faire_attendre_ssi (v : Version) (t : Nat) (c : Contestation) :
    suite v t c = .attendre ↔
      c.cible = .regle ∧ c.represente = true ∧ ∃ d, v.reviserLe = some d ∧ t < d := by
  cases hc : c.cible <;> cases hr : c.represente <;> cases hv : v.reviserLe <;>
    simp [suite, datePassee, hc, hr, hv, Nat.not_le]

/-- **Sans date déclarée, personne n'attend.** Même leçon que `repli_sans_echeance_degenere` (PR-3) : un délai sans terme n'en est
    pas un. -/
theorem sans_date_personne_n_attend (v : Version) (t : Nat) (c : Contestation) (h : v.reviserLe = none) :
    suite v t c ≠ .attendre := by
  intro ha
  obtain ⟨_, _, d, hd, _⟩ := (faire_attendre_ssi v t c).mp ha
  rw [h] at hd; cases hd

/-- **L'attente a une fin**, quelles que soient la règle et la contestation. -/
theorem l_attente_a_une_fin (v : Version) (c : Contestation) : ∃ T, ∀ t, T ≤ t → suite v t c ≠ .attendre := by
  refine ⟨v.reviserLe.getD 0, fun t ht ha => ?_⟩
  obtain ⟨_, _, d, hd, hlt⟩ := (faire_attendre_ssi v t c).mp ha
  rw [hd] at ht
  exact absurd ht (Nat.not_le.mpr hlt)

/-- **Ablation : une date que l'on repousse chaque jour, sans réviser, fait attendre toujours.** D'où le §4 : seul un examen avec les
    concernés fixe une nouvelle date. -/
theorem une_date_qui_recule_fait_attendre_toujours (v : Version) (c : Contestation) (hc : c.cible = .regle)
    (hr : c.represente = true) (t : Nat) : suite { v with reviserLe := some (t + 1) } t c = .attendre :=
  (faire_attendre_ssi _ t c).mpr ⟨hc, hr, t + 1, rfl, Nat.lt_succ_self t⟩

/-- Version témoin : posée au jour 1, à réviser au jour 10. Le point 7 est rempli par la demande 1, le point 8 par les demandes 1
    et 2. -/
def versionType : Version := ⟨1, some 10, [⟨7, fun x => x == 1⟩, ⟨8, fun x => x == 1 || x == 2⟩]⟩

/-- **Témoin discriminant** : le même désaccord attend au jour 9 et s'examine au jour 10 ; un tort se corrige au jour 9 ; un auteur
    dont personne ne partageait la situation est entendu au jour 9 ; sans date, personne n'attend. -/
theorem attente_temoin_discriminant :
    suite versionType 9 ⟨.regle, 7, 5, true⟩ = .attendre
  ∧ suite versionType 10 ⟨.regle, 7, 5, true⟩ = .examiner
  ∧ suite versionType 9 ⟨.decision, 7, 5, true⟩ = .corriger
  ∧ suite versionType 9 ⟨.regle, 7, 5, false⟩ = .examiner
  ∧ suite { versionType with reviserLe := none } 9 ⟨.regle, 7, 5, true⟩ = .examiner := by
  decide

/-! ## 3. Ce que la règle répond, avant et après la date -/

/-- Une contestation écrite depuis la convention, et qui doit être examinée au jour `t`. -/
def aExaminer (v : Version) (t : Nat) (c : Contestation) : Bool :=
  decide (v.poseeLe < c.ecriteLe) && decide (c.ecriteLe ≤ t) && suite v t c == .examiner

/-- Les points à l'examen au jour `t`. -/
def pointsOuverts (v : Version) (t : Nat) (C : List Contestation) : List Nat :=
  (C.filter (aExaminer v t)).map (·.repere)

/-- **Un désaccord écrit avant la date compte dès qu'elle passe** (première précision du porteur, 28/12/2026). -/
theorem un_desaccord_ecrit_avant_la_date_compte_des_qu_elle_passe (v : Version) (c : Contestation) (d t : Nat)
    (hd : v.reviserLe = some d) (hc : c.cible = .regle) (hr : c.represente = true)
    (h1 : v.poseeLe < c.ecriteLe) (h2 : c.ecriteLe ≤ t) : aExaminer v t c = true ↔ d ≤ t := by
  by_cases h : d ≤ t <;> simp [aExaminer, suite, datePassee, hd, hc, hr, h1, h2, h]

inductive Reponse where
  | oui | enAttente | non | sansRegle
  deriving DecidableEq, Repr

/-- La réponse d'une version à la demande `x` quand les points `O` sont à l'examen : oui si tout est rempli ; en attente si tout ce qui
    manque est à l'examen ; non sinon. -/
def reponse (v : Version) (O : List Nat) (x : Nat) : Reponse :=
  if v.points.all (fun p => p.remplit x) then .oui
  else if v.points.all (fun p => p.remplit x || O.contains p.repere) then .enAttente
  else .non

/-- La version en vigueur au jour `t` : la dernière posée. **La date de révision n'est pas lue.** -/
def versionAu (J : List Version) (t : Nat) : Option Version := (J.filter (fun v => decide (v.poseeLe ≤ t))).getLast?

/-- La réponse à la demande `x` au jour `t`, pour les conventions `J` et les contestations écrites `C`. -/
def reponseAu (J : List Version) (C : List Contestation) (t x : Nat) : Reponse :=
  match versionAu J t with
  | none   => .sansRegle
  | some v => reponse v (pointsOuverts v t C) x

/-- **La date ne change aucune réponse.** Sans contestation, on peut avancer, reculer ou effacer toutes les dates de révision : chaque
    demande reçoit la même réponse, chaque jour. La date ne fait pas tomber la règle. -/
theorem la_date_ne_change_aucune_reponse (J : List Version) (f : Version → Option Nat) (t x : Nat) :
    reponseAu (J.map (fun v => { v with reviserLe := f v })) [] t x = reponseAu J [] t x := by
  have h : versionAu (J.map (fun v => { v with reviserLe := f v })) t
      = (versionAu J t).map (fun v => { v with reviserLe := f v }) := by
    simp only [versionAu, List.filter_map, List.getLast?_map]
    rfl
  simp only [reponseAu, h]
  cases versionAu J t <;> rfl

/-- **Ni la date ni une contestation ne font entrer quelqu'un** : un oui suppose tous les points remplis, et rien d'autre. -/
theorem ni_la_date_ni_la_contestation_ne_font_entrer_personne (J : List Version) (C : List Contestation) (t x : Nat) :
    reponseAu J C t x = .oui ↔ ∃ v, versionAu J t = some v ∧ v.points.all (fun p => p.remplit x) = true := by
  cases h : versionAu J t with
  | none => simp [reponseAu, h]
  | some v =>
    simp only [reponseAu, h, reponse]
    split <;> rename_i h1
    · simp only [true_iff]; exact ⟨v, rfl, h1⟩
    · constructor
      · intro ha; split at ha <;> cases ha
      · rintro ⟨w, hw, hx⟩; cases hw; exact absurd hx h1

/-- **Une contestation change des refus en attentes, rien d'autre** (deuxième précision du porteur) : une réponse qui diffère de celle
    donnée sans contestation est une attente, et elle remplace un non. Les accords continuent. -/
theorem une_contestation_ne_suspend_que_des_refus (v : Version) (O : List Nat) (x : Nat)
    (h : reponse v O x ≠ reponse v [] x) : reponse v O x = .enAttente ∧ reponse v [] x = .non := by
  unfold reponse at h ⊢
  by_cases h1 : v.points.all (fun p => p.remplit x) = true
  · simp [h1] at h
  · have e : (fun p : Point => p.remplit x || ([] : List Nat).contains p.repere) = fun p => p.remplit x := by
      funext p; exact Bool.or_false _
    rw [e] at h ⊢
    by_cases h2 : v.points.all (fun p => p.remplit x || O.contains p.repere) = true
    · simp only [h1, h2]; exact ⟨rfl, rfl⟩
    · simp only [h1, h2] at h; exact absurd rfl h

/-- **Un refus fondé sur un autre point tient** : tant qu'un point non contesté manque, la demande reste refusée. -/
theorem un_refus_sur_un_autre_point_tient (v : Version) (O : List Nat) (x : Nat) (p : Point) (hp : p ∈ v.points)
    (hm : p.remplit x = false) (hO : O.contains p.repere = false) : reponse v O x = .non := by
  have h1 : ¬ v.points.all (fun q => q.remplit x) = true := by
    intro h; rw [List.all_eq_true] at h; have := h p hp; rw [hm] at this; cases this
  have h2 : ¬ v.points.all (fun q => q.remplit x || O.contains q.repere) = true := by
    intro h; rw [List.all_eq_true] at h; have := h p hp; rw [hm, hO] at this; cases this
  simp only [reponse, h1, h2]; rfl

/-- **Témoin discriminant** : au jour 10, la demande 1 remplit tout, la demande 2 manque le seul point 7, la demande 3 manque les deux.
    Une contestation du point 7 met la demande 2 en attente et laisse la 1 acceptée, la 3 refusée ; la veille, elle attendait. Une
    contestation du jour 12 ne compte pas encore au jour 10. -/
theorem reponse_temoin_discriminant :
    reponseAu [versionType] [⟨.regle, 7, 5, true⟩] 10 1 = .oui
  ∧ reponseAu [versionType] [⟨.regle, 7, 5, true⟩] 10 2 = .enAttente
  ∧ reponseAu [versionType] [⟨.regle, 7, 5, true⟩] 10 3 = .non
  ∧ reponseAu [versionType] [⟨.regle, 7, 5, true⟩] 9 2 = .non
  ∧ reponseAu [versionType] [] 10 2 = .non
  ∧ reponseAu [versionType] [⟨.regle, 7, 12, true⟩] 10 2 = .non := by
  decide

/-! ### Deux sémantiques écartées -/

/-- Première sémantique écartée, la caducité : la règle cesse à sa date. -/
def reponseCaduque (J : List Version) (t x : Nat) : Reponse :=
  match versionAu J t with
  | none   => .sansRegle
  | some v => if datePassee v t then .sansRegle else reponse v [] x

/-- **Sous la caducité, la réponse change à la date sans que personne ait décidé** : la même demande, remplissant toute la règle, passe
    d'un oui à plus rien. Sous la convention, elle garde son oui. -/
theorem la_caducite_change_la_reponse_sans_decision :
    reponseCaduque [versionType] 9 1 = .oui ∧ reponseCaduque [versionType] 10 1 = .sansRegle
  ∧ reponseAu [versionType] [] 9 1 = .oui ∧ reponseAu [versionType] [] 10 1 = .oui := by
  decide

/-- Seconde sémantique écartée (clause retirée le 28/12/2026) : la date passée, la règle ne sert plus à refuser. -/
def reponseSansRefus (v : Version) (t x : Nat) : Reponse :=
  if datePassee v t && reponse v [] x == .non then .oui else reponse v [] x

/-- **Sous la clause écartée, tout le monde entre dès que la date passe** : il suffit de faire manquer la réunion. -/
theorem la_clause_ecartee_fait_entrer_tout_le_monde (v : Version) (t : Nat) (h : datePassee v t = true) (x : Nat) :
    reponseSansRefus v t x = .oui := by
  by_cases h1 : v.points.all (fun p => p.remplit x) = true
  · simp [reponseSansRefus, reponse, h1]
  · have e : (fun p : Point => p.remplit x || ([] : List Nat).contains p.repere) = fun p => p.remplit x := by
      funext p; exact Bool.or_false _
    have hn : reponse v [] x = .non := by unfold reponse; rw [e]; simp only [h1]; rfl
    unfold reponseSansRefus; rw [h, hn]; rfl

/-! ## 4. Réviser : seul un examen avec les concernés fixe une nouvelle date -/

/-- Un examen de la règle : la reprise au sens de PR-61, le jour où il s'est tenu, la date et les points qu'il arrête. -/
structure Examen where
  revision  : ProfRegPR61.Revision
  tenuLe    : Nat
  prochaine : Option Nat
  points    : List Point

/-- **L'examen vaut révision** s'il réunit les quatre conditions de PR-61 et fixe une date à venir. -/
def vautRevision (E : Examen) : Bool :=
  ProfRegPR61.reprenable E.revision &&
    match E.prochaine with
    | some d => decide (E.tenuLe < d)
    | none   => false

/-- La version après l'examen : une nouvelle s'il vaut révision, la même sinon. -/
def apres (v : Version) (E : Examen) : Version :=
  if vautRevision E then ⟨E.tenuLe, E.prochaine, E.points⟩ else v

/-- **Un examen sans les concernés ne repousse pas la date** : il laisse la règle, sa date et ses contestations où elles étaient. -/
theorem un_examen_sans_les_concernes_ne_repousse_pas_la_date (v : Version) (E : Examen)
    (h : ProfRegPR61.concernesParties E.revision = false) : apres v E = v := by
  simp [apres, vautRevision, ProfRegPR61.sans_les_concernes_pas_de_reprise E.revision h]

/-- **Aucune suite d'examens irréguliers ne lève la contestation** : elle reste à examiner tant qu'aucun examen ne vaut révision. -/
theorem aucun_examen_irregulier_ne_leve_la_contestation (Es : List Examen) (h : ∀ E ∈ Es, vautRevision E = false)
    (v : Version) (t : Nat) (c : Contestation) : aExaminer (Es.foldl apres v) t c = aExaminer v t c := by
  induction Es generalizing v with
  | nil => rfl
  | cons E l ih =>
    have hE : apres v E = v := by simp [apres, h E (List.mem_cons_self ..)]
    rw [List.foldl_cons, hE]
    exact ih (fun F hF => h F (List.mem_cons_of_mem _ hF)) v

/-- **Un examen qui vaut révision ferme les contestations qu'il a pu lire**, à toute date ultérieure : pas de relance sans contestation
    nouvelle (patron `pas_de_relance_sans_constat`, PR-57 ; NT-ARCH §B.2ter.3). -/
theorem l_examen_ferme_les_contestations_qu_il_a_lues (v : Version) (E : Examen) (c : Contestation)
    (hE : vautRevision E = true) (hc : c.ecriteLe ≤ E.tenuLe) (t : Nat) : aExaminer (apres v E) t c = false := by
  simp [aExaminer, apres, hE, Nat.not_lt.mpr hc]

/-- **Le droit de faire attendre revient avec la nouvelle date** : une contestation écrite après l'examen attend la date suivante. -/
theorem une_contestation_ulterieure_attend_la_date_suivante (v : Version) (E : Examen) (c : Contestation) (d t : Nat)
    (hE : vautRevision E = true) (hd : E.prochaine = some d) (ht : t < d) (hc : c.cible = .regle)
    (hr : c.represente = true) : suite (apres v E) t c = .attendre :=
  (faire_attendre_ssi _ t c).mpr ⟨hc, hr, d, by simp [apres, hE, hd], ht⟩

/-- Un examen témoin : la reprise type de PR-61, tenue au jour 12, qui garde les points de la version type et fixe le jour 20. -/
def examenType : Examen := ⟨ProfRegPR61.revisionType, 12, some 20, versionType.points⟩

/-- **Garder la règle vaut révision — témoin discriminant** : l'examen type garde les points, déplace la date et ferme la contestation
    du jour 5. Le même examen sans date nouvelle, avec une date qui n'est pas à venir, ou sans un des concernés, ne vaut pas révision. -/
theorem revision_temoin_discriminant :
    vautRevision examenType = true
  ∧ (apres versionType examenType).reviserLe = some 20
  ∧ reponse (apres versionType examenType) [] 2 = reponse versionType [] 2
  ∧ aExaminer versionType 15 ⟨.regle, 7, 5, true⟩ = true
  ∧ aExaminer (apres versionType examenType) 15 ⟨.regle, 7, 5, true⟩ = false
  ∧ vautRevision { examenType with prochaine := none } = false
  ∧ vautRevision { examenType with prochaine := some 12 } = false
  ∧ vautRevision { examenType with revision := { ProfRegPR61.revisionType with representants := [] } } = false := by
  decide

/-! ## 5. Les réponses déjà données -/

/-- **Une nouvelle version ne change aucune réponse donnée avant elle** : une réponse se lit au jour où elle a été donnée. -/
theorem une_nouvelle_version_ne_change_pas_les_reponses_passees (J : List Version) (w : Version) (C : List Contestation)
    (s x : Nat) (h : s < w.poseeLe) : reponseAu (J ++ [w]) C s x = reponseAu J C s x := by
  have hw : versionAu (J ++ [w]) s = versionAu J s := by
    simp [versionAu, List.filter_append, Nat.not_le.mpr h]
  simp only [reponseAu, hw]

/-! ## 6. Raccords -/

/-- **Ouvrir n'est pas réviser** (PR-57) : une contestation ouvre la phase même sans les concernés ; l'examen ainsi tenu ne repousse
    pourtant pas la date. PR-57 garde l'entrée, PR-76 garde la sortie. -/
theorem ouvrir_n_est_pas_reviser (v : Version) (E : Examen) (h : ProfRegPR61.concernesParties E.revision = false) :
    ProfRegPR57.ouvre .contestationConcernee false = true ∧ (apres v E).reviserLe = v.reviserLe := by
  refine ⟨rfl, ?_⟩
  rw [un_examen_sans_les_concernes_ne_repousse_pas_la_date v E h]

/-- **L'attente porte sur l'examen, jamais sur la saisine** (PR-61, décision n° 71-e) : fermer la saisine à tous jusqu'à la date
    empêche la reprise. On peut faire attendre une contestation, non empêcher de l'écrire. -/
theorem fermer_la_saisine_jusqu_a_la_date_empeche_la_reprise (r : ProfRegPR61.Revision) (c : Nat)
    (ho : r.objectifRecu = none) (hc : c ∈ r.concernes) (hs : r.saisissants = some []) :
    ProfRegPR61.reprenable r = false :=
  ProfRegPR61.un_concerne_sans_voie_de_saisine_empeche_la_reprise r c [] ho hc hs (by simp) (by simp)

/-- **Une reconduction tacite n'est pas une convention** (PR-74) : la convention ne suit que la délibération. Une règle qui continue en
    silence reste la même version, avec sa date passée. -/
theorem une_reconduction_tacite_n_est_pas_une_convention :
    ProfRegPR74.traceValide [.deliberation, .convention, .convention] = false
  ∧ ProfRegPR74.traceValide [.deliberation, .convention, .deliberation, .convention] = true
  ∧ ProfRegPR74.traceValide [.deliberation, .convention, .rechercheIntervention, .deliberation, .convention] = true := by
  decide

/-- La règle est-elle rouverte au jour `t` ? `remplace` : elle a été conclue en remplaçant un absent qui ne peut pas contester
    (R-DEBLOCAGE-EXISTENTIEL) ; la date suffit alors. Sinon il faut une contestation. -/
def rouverte (remplace : Bool) (v : Version) (t : Nat) (C : List Contestation) : Bool :=
  (remplace && datePassee v t) || !(pointsOuverts v t C).isEmpty

/-- **Deux effets d'une date, selon qui peut contester** (NT-G10 §4, condition 4) : là où un absent a été remplacé, la date passée
    rouvre d'elle-même ; ailleurs, sans contestation, elle ne rouvre rien. -/
theorem la_date_rouvre_seule_la_ou_un_absent_est_remplace (v : Version) (t : Nat) :
    (datePassee v t = true → rouverte true v t [] = true) ∧ rouverte false v t [] = false := by
  refine ⟨fun h => ?_, ?_⟩
  · simp [rouverte, h]
  · simp [rouverte, pointsOuverts]

/-- **Témoin discriminant** : au jour 10, sans contestation, la règle ne se rouvre que si un absent a été remplacé ; avec une
    contestation, elle se rouvre dans les deux cas. -/
theorem rouverture_temoin_discriminant :
    rouverte true versionType 10 [] = true ∧ rouverte false versionType 10 [] = false
  ∧ rouverte false versionType 10 [⟨.regle, 7, 5, true⟩] = true
  ∧ rouverte true versionType 9 [] = false := by
  decide

end ProfRegPR76
