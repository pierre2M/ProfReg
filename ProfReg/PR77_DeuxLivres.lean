import ProfReg.PR31_BonneFormationDeclarative
import ProfReg.PR33_EffetDuDefaut
import ProfReg.PR55_CorpusNonConsenti
import ProfReg.PR76_DateDeRevision
/-!
# PR-77 — Dix règles, deux livres : le carnet de qui soigne, le livre de qui décide

Décision n° 212 du porteur (28/12/2026) : CONV-22, NT-G6 §2.1septies, Annexe méthodologique §A.15.19. Origine : « Dix règles pour le
registre », réponse à « Faut pas pucer ». La règle 9 est traitée dans PR-76 ; ce fichier traite les neuf autres, et les dix ensemble.
Ensemble Ontologie : `mrc-pced.ttl` et `mrc-pced-shapes.ttl` §46 (`DX_…Shape`).

**Les dix règles.** (1) Dire d'où vient le registre. (2) Nommer ses lecteurs. (3) Regarder avant d'écrire. (4) Viser qui a promis.
(5) Dater les pouvoirs, pas les présences. (6) Ne numéroter personne. (7) Ne rien conclure d'un blanc. (8) Ne rien prendre à qui refuse.
(9) Ne pas faire du registre la clé. (10) Pouvoir finir.

**Ce que le fichier établit.**
· **Les dix tiennent ensemble** : il reste, dans chaque livre, une ligne qui les respecte toutes et qui oblige quelqu'un. Et **aucune
  n'est superflue** : pour chacune, une ligne n'enfreint qu'elle.
· **Deux livres** : ce qui est dû par qui décide (dire qui, jusqu'à quand, pourquoi, ouvrir, garder) n'est jamais dû par qui soigne. Un
  manque n'est donc un défaut que dans le livre de qui décide.
· **Lecteurs et copies (2)** : sans accord ni loi, aucune copie ne part ; la loi passe outre un refus, jamais outre l'avertissement ;
  nommer ses lecteurs n'arrête pas une saisie : seul ce qui n'est pas écrit est à l'abri.
· **Mesure (3)** : là où PR-31 marque une inscription sans interprète, la règle refuse la mesure que personne n'a vue.
· **Qui l'on vise (4)** : par le critère de PR-33, une ligne tournée contre qui soigne relève de la branche 1bis (refus) ; sans ce
  troisième cas, elle irait en délibération.
· **Le blanc (7)** : il n'établit rien, dans aucun sens. PR-57 le disait déjà du constat non instruit.
· **Le refus (8)** : un seul refus suffit, quel que soit le nombre d'accords ; PR-55 laisse aujourd'hui passer une majorité. Le registre
  ne distingue pas un refus d'une demande jamais faite : il ne peut donc pas dire qui a refusé.
· **Finir (10)** : relire garde ce sur quoi un autre compte et n'altère aucune ligne gardée ; sur un support ineffaçable, rien ne finit.

**Ce qu'il n'établit pas.** Que les règles soient justes, ni qu'un groupe les suive. Que « soigner » et « décider » se séparent : la même
personne fait souvent les deux ; c'est la ligne qui choisit son livre, non la personne. Qu'une ligne sans nom ne désigne personne : dans
un groupe de cinq maisons, un rôle et une date suffisent à reconnaître quelqu'un. `[LIMITE DÉCLARÉE]` Les champs sont des déclarations,
supposées sincères. Personnes et dates sont des entiers.
-/

namespace ProfRegPR77

/-! ## 1. Le modèle -/

/-- Les deux livres. -/
inductive Livre where
  | soin      -- le carnet de qui soigne
  | pouvoir   -- le livre de qui décide pour d'autres
  deriving DecidableEq, Repr

inductive Designation where
  | role | nom | numero
  deriving DecidableEq, Repr

/-- Qui une ligne oblige. -/
inductive Vise where
  | personne      -- elle n'oblige personne
  | quiSoigne     -- une personne qui soigne
  | quiAPromis    -- un groupe ou une institution
  deriving DecidableEq, Repr

structure Registre where
  livre     : Livre
  /-- La première page dit qui l'a proposé, et pourquoi (1). -/
  origine   : Bool
  /-- Le support peut être détruit (10). -/
  effacable : Bool
  deriving DecidableEq, Repr

structure Ligne where
  /-- Les lecteurs nommés ; `none` : non dit (2). -/
  lecteurs   : Option (List Nat)
  /-- Un chiffre relevé par un instrument (3). -/
  mesure     : Bool
  /-- Quelqu'un a vu la bête ou l'herbe (3). -/
  vu         : Bool
  vise       : Vise
  /-- Elle note que quelqu'un était là, tel jour (5). -/
  presence   : Bool
  /-- Elle note un pouvoir exercé sur d'autres (5). -/
  pouvoir    : Bool
  /-- Jusqu'à quand ce pouvoir dure (5). -/
  terme      : Option Nat
  designe    : Designation
  /-- Une case est restée vide (7). -/
  blanc      : Bool
  /-- On en a tiré une note ou une sanction (7). -/
  conclusion : Bool
  /-- L'accord de chacun de ceux dont elle prend le savoir (8). -/
  accords    : List Bool
  /-- Elle refuse quelque chose à qui n'a pas de registre (9). -/
  cle        : Bool
  deriving DecidableEq, Repr

/-! ## 2. Les dix règles, ensemble -/

def regle1 (R : Registre) : Bool := R.origine
def regle2 (l : Ligne) : Bool := l.lecteurs.isSome
def regle3 (l : Ligne) : Bool := !l.mesure || l.vu
def regle4 (l : Ligne) : Bool := l.vise != .quiSoigne
def regle5 (l : Ligne) : Bool := !l.presence && (!l.pouvoir || l.terme.isSome)
def regle6 (l : Ligne) : Bool := l.designe != .numero
def regle7 (l : Ligne) : Bool := !(l.blanc && l.conclusion)
def regle8 (l : Ligne) : Bool := l.accords.all id
def regle9 (l : Ligne) : Bool := !l.cle
def regle10 (R : Registre) : Bool := R.livre == .pouvoir || R.effacable

/-- Les dix règles, dans l'ordre, comme une liste de réponses. -/
def dixRegles (R : Registre) (l : Ligne) : List Bool :=
  [regle1 R, regle2 l, regle3 l, regle4 l, regle5 l, regle6 l, regle7 l, regle8 l, regle9 l, regle10 R]

/-- La ligne entre si les dix règles sont tenues. -/
def entre (R : Registre) (l : Ligne) : Bool := (dixRegles R l).all id

def carnetType : Registre := ⟨.soin, true, true⟩
def livreType : Registre := ⟨.pouvoir, true, false⟩

/-- Une ligne témoin du carnet : lue par 3 et 4 ; un chiffre, que quelqu'un a vu ; elle oblige qui a promis ; un rôle la signe. -/
def ligneType : Ligne := ⟨some [3, 4], true, true, .quiAPromis, false, false, none, .role, false, false, [true, true], false⟩

/-- Une ligne témoin du livre de qui décide : un pouvoir nommé, avec son terme. -/
def lignePouvoir : Ligne := { ligneType with mesure := false, pouvoir := true, terme := some 2027, designe := .nom, accords := [] }

/-- **Les dix règles tiennent ensemble** : dans chaque livre, une ligne les respecte toutes et oblige quelqu'un. À force de rayer, il
    reste donc une ligne. Que des personnes la trouvent utile et sans danger, seul un essai le dirait. -/
theorem les_dix_regles_tiennent_ensemble :
    entre carnetType ligneType = true ∧ ligneType.vise = .quiAPromis
  ∧ entre livreType lignePouvoir = true ∧ lignePouvoir.vise = .quiAPromis := by
  decide

/-- Dix écarts à la ligne et au carnet types ; le i-ème enfreint la règle i. -/
def ecarts : List (Registre × Ligne) :=
  [ ({ carnetType with origine := false }, ligneType),
    (carnetType, { ligneType with lecteurs := none }),
    (carnetType, { ligneType with vu := false }),
    (carnetType, { ligneType with vise := .quiSoigne }),
    (carnetType, { ligneType with presence := true }),
    (carnetType, { ligneType with designe := .numero }),
    (carnetType, { ligneType with blanc := true, conclusion := true }),
    (carnetType, { ligneType with accords := [true, false] }),
    (carnetType, { ligneType with cle := true }),
    ({ carnetType with effacable := false }, ligneType) ]

/-- **Aucune règle n'est superflue** : pour chacune, une ligne n'enfreint qu'elle, et n'entre pas. -/
theorem aucune_regle_n_est_superflue :
    (List.range 10).all (fun i =>
      match ecarts[i]? with
      | some (R, l) => (dixRegles R l == (List.range 10).map (fun j => j != i)) && !entre R l
      | none => false) = true := by
  decide

/-- **La règle 5 a deux moitiés** : un pouvoir sans terme et une présence l'enfreignent ; un pouvoir avec son terme, non. Un blanc dont
    on ne conclut rien n'enfreint pas la règle 7. -/
theorem regles_temoin_discriminant :
    regle5 { lignePouvoir with terme := none } = false ∧ regle5 { ligneType with presence := true } = false
  ∧ regle5 lignePouvoir = true ∧ regle7 { ligneType with blanc := true } = true
  ∧ regle10 { carnetType with effacable := false } = false ∧ regle10 livreType = true := by
  decide

/-! ## 3. Deux livres -/

/-- Cinq gestes que l'on peut attendre de qui tient un livre. -/
inductive Geste where
  | direQui | direJusquAQuand | direPourquoiOnRefuse | ouvrirAQuiEnDepend | garderTantQuOnEnDepend
  deriving DecidableEq, Repr

/-- Le geste est-il dû ? -/
def du : Livre → Geste → Bool
  | .pouvoir, _ => true
  | .soin,    _ => false

/-- Un geste qui manque est un défaut si, et seulement si, il était dû. -/
def defaut (L : Livre) (faits : List Geste) (g : Geste) : Bool := du L g && !faits.contains g

/-- **Un manque n'est un défaut que dans le livre de qui décide.** Rien de ce que le carnet tait ne se retourne contre qui soigne. -/
theorem un_manque_n_est_un_defaut_que_pour_qui_decide (L : Livre) (faits : List Geste) (g : Geste) :
    defaut L faits g = true ↔ L = .pouvoir ∧ faits.contains g = false := by
  cases L <;> simp [defaut, du]

/-- **Témoin discriminant** : le même silence (ne pas dire pourquoi l'on refuse) est un défaut dans un livre, et pas dans l'autre. -/
theorem livres_temoin_discriminant :
    defaut .pouvoir [.direQui] .direPourquoiOnRefuse = true ∧ defaut .soin [.direQui] .direPourquoiOnRefuse = false
  ∧ defaut .pouvoir [.direQui] .direQui = false := by
  decide

/-! ## 4. Lecteurs, copies, saisie (2) -/

/-- Une copie qui sort : l'accord de ceux qui ont écrit, le texte qui l'exige, le jour où elle part, le jour où ils l'apprennent. -/
structure Copie where
  accords     : List Bool
  exigee      : Bool
  partieLe    : Nat
  avertisLe   : Option Nat
  deriving DecidableEq, Repr

/-- La copie est régulière si tous ont donné leur accord, ou si la loi l'exige et qu'ils l'apprennent le jour même. -/
def copieReguliere (c : Copie) : Bool := c.accords.all id || (c.exigee && c.avertisLe == some c.partieLe)

/-- **Sans accord ni loi, aucune copie ne part.** -/
theorem sans_accord_ni_loi_aucune_copie (c : Copie) (h : false ∈ c.accords) (hl : c.exigee = false) : copieReguliere c = false := by
  have ha : c.accords.all id = false := by
    rw [Bool.eq_false_iff]; intro hx; rw [List.all_eq_true] at hx; exact absurd (hx false h) (by decide)
  simp [copieReguliere, ha, hl]

/-- **La loi passe outre un refus, jamais outre l'avertissement.** -/
theorem la_loi_ne_dispense_pas_d_avertir (c : Copie) (h : false ∈ c.accords) :
    copieReguliere c = true ↔ c.exigee = true ∧ c.avertisLe = some c.partieLe := by
  have ha : c.accords.all id = false := by
    rw [Bool.eq_false_iff]; intro hx; rw [List.all_eq_true] at hx; exact absurd (hx false h) (by decide)
  simp [copieReguliere, ha]

theorem copie_temoin_discriminant :
    copieReguliere ⟨[true, true], false, 10, none⟩ = true ∧ copieReguliere ⟨[true, false], false, 10, none⟩ = false
  ∧ copieReguliere ⟨[true, false], true, 10, some 10⟩ = true ∧ copieReguliere ⟨[true, false], true, 10, some 11⟩ = false := by
  decide

/-- Ce que `x` peut lire : les lignes qui le nomment. Une ligne sans lecteur nommé n'est ouverte à personne d'autre (RSO-8). -/
def ouvertA (x : Nat) (page : List Ligne) : List Ligne := page.filter (fun l => (l.lecteurs.getD []).contains x)

/-- Ce qu'une saisie emporte : tout ce qui est écrit, quels que soient les lecteurs nommés. -/
def saisie (page : List Ligne) : List Ligne := page

/-- **Nommer ses lecteurs n'arrête pas une saisie.** Une ligne fermée à quelqu'un part quand même si la page est saisie. Des trois
    protections (ne pas écrire, ne désigner personne, interdire un usage), seule la première tient devant la loi. -/
theorem nommer_ses_lecteurs_n_arrete_pas_une_saisie (page : List Ligne) (l : Ligne) (x : Nat) (h : l ∈ page)
    (hx : (l.lecteurs.getD []).contains x = false) : l ∉ ouvertA x page ∧ l ∈ saisie page := by
  refine ⟨fun ho => ?_, h⟩
  have := (List.mem_filter.mp ho).2
  rw [hx] at this; cases this

/-- **Sans lecteur nommé, la ligne n'est ouverte à personne d'autre**, et la règle 2 la refuse. -/
theorem sans_lecteur_nomme_la_ligne_ne_s_ouvre_a_personne (page : List Ligne) (l : Ligne) (x : Nat) (h : l.lecteurs = none) :
    l ∉ ouvertA x page ∧ regle2 l = false := by
  refine ⟨fun ho => ?_, by simp [regle2, h]⟩
  have := (List.mem_filter.mp ho).2
  simp [h] at this

/-! ## 5. Ce qui n'entre pas (3, 4, 7, 8) -/

/-- **Une mesure que personne n'a vue n'entre pas ; PR-31 l'aurait inscrite avec un marqueur.** Un capteur remplit S et P, sans
    interprète. -/
theorem une_mesure_que_personne_n_a_vue_n_entre_pas (R : Registre) (l : Ligne) (hm : l.mesure = true) (hv : l.vu = false) :
    entre R l = false ∧ ProfRegPR31.marqueurSansInterprete ⟨1, some 1, some 1, none⟩ = true := by
  refine ⟨?_, rfl⟩
  simp [entre, dixRegles, regle3, hm, hv]

/-- Une ligne tournée contre qui soigne, lue par le critère de PR-33 : elle dit qui porte (branche 4), et son inscription est le
    dommage (branche 1bis). -/
def ligneContreQuiSoigne : ProfRegPR33.Defaut :=
  { ProfRegPR33.aucun with inscriptionDommageable := true, attribution := true }

/-- **Troisième cas de la branche 1bis** : la ligne est refusée (E1). Sans ce cas, le même défaut irait en délibération (E3), donc
    serait inscrit : c'est ce que la règle 4 interdit. -/
theorem la_ligne_contre_qui_soigne_est_refusee_non_deliberee :
    ProfRegPR33.classer ligneContreQuiSoigne = .E1
  ∧ ProfRegPR33.classer { ligneContreQuiSoigne with inscriptionDommageable := false } = .E3 := by
  decide

/-- Ce qu'un blanc établit. -/
structure Lecture where
  conforme : Bool
  fautif   : Bool
  deriving DecidableEq, Repr

def lireUneCase : Option Bool → Lecture
  | some b => ⟨b, !b⟩
  | none   => ⟨false, false⟩

/-- **Un blanc n'établit rien, dans aucun sens** : ni que tout va bien, ni que quelqu'un a manqué. C'est déjà la lecture de PR-57 pour
    un constat non instruit : ni alignement, ni signal. -/
theorem un_blanc_n_etablit_rien (k : ProfRegPR57.Constat) (h : k.effet = .nonInstruit) :
    lireUneCase none = ⟨false, false⟩
  ∧ ProfRegPR57.alignementAtteste k = false ∧ ProfRegPR57.signalCPA k = false :=
  ⟨rfl, (ProfRegPR57.non_instruit_ne_vaut_pas_aligne k h).1, (ProfRegPR57.non_instruit_ne_vaut_pas_aligne k h).2.1⟩

/-- **Un seul refus suffit**, quel que soit le nombre des accords. -/
theorem un_seul_refus_suffit (R : Registre) (l : Ligne) (h : false ∈ l.accords) : entre R l = false := by
  have ha : l.accords.all id = false := by
    rw [Bool.eq_false_iff]; intro hx; rw [List.all_eq_true] at hx; exact absurd (hx false h) (by decide)
  simp [entre, dixRegles, regle8, ha]

/-- **PR-55 laisse passer une majorité** : le même refus d'une personne joignable ne lève aucun signal en validation majoritaire, et le
    lève en validation experte. La règle 8 étend la garde à tous les modes. -/
theorem PR55_laisse_passer_une_majorite :
    ProfRegPR55.signal ⟨false, .majoritaire, false, [⟨true, .joignable, none, false⟩, ⟨false, .joignable, none, false⟩]⟩ = false
  ∧ ProfRegPR55.signal ⟨false, .expertal, false, [⟨true, .joignable, none, false⟩, ⟨false, .joignable, none, false⟩]⟩ = true
  ∧ regle8 { ligneType with accords := [true, false] } = false := by
  decide

/-- Ce qui s'est passé avec quelqu'un dont on voulait le savoir. -/
inductive Reponse where
  | accord | refus | jamaisDemande
  deriving DecidableEq, Repr

/-- Ce que le registre en garde : ceux qui ont donné leur accord, et rien d'autre. -/
def vueDuRegistre (s : List (Nat × Reponse)) : List Nat := (s.filter (fun p => p.2 == .accord)).map (·.1)

/-- Remplacer chaque refus par une demande jamais faite. -/
def oublier (p : Nat × Reponse) : Nat × Reponse := if p.2 = .refus then (p.1, .jamaisDemande) else p

/-- **Le registre ne peut pas dire qui a refusé** : il est le même si chaque refus avait été une demande jamais faite. -/
theorem le_registre_ne_dit_pas_qui_a_refuse (s : List (Nat × Reponse)) : vueDuRegistre (s.map oublier) = vueDuRegistre s := by
  induction s with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨n, r⟩
    simp only [vueDuRegistre] at ih ⊢
    cases r <;> simp [oublier, ih]

/-! ## 6. Pouvoir finir (10) -/

/-- Une ligne, et si quelqu'un d'autre compte sur elle (une dette envers lui, une décision qui le touche). -/
structure Page where
  ligne   : Ligne
  autrui  : Bool

/-- Relire : on garde ce que le groupe choisit, et ce sur quoi un autre compte. Sur un support ineffaçable, tout reste. -/
def relire (R : Registre) (garde : Ligne → Bool) (P : List Page) : List Page :=
  if R.effacable then P.filter (fun p => garde p.ligne || p.autrui) else P

/-- **On ne détruit pas ce sur quoi un autre compte.** -/
theorem on_ne_detruit_pas_ce_sur_quoi_un_autre_compte (R : Registre) (garde : Ligne → Bool) (P : List Page) (p : Page)
    (hp : p ∈ P) (ha : p.autrui = true) : p ∈ relire R garde P := by
  unfold relire; split
  · exact List.mem_filter.mpr ⟨hp, by simp [ha]⟩
  · exact hp

/-- **Détruire n'est pas altérer** : ce qui reste était déjà là, tel quel. La règle 10 ne touche donc pas à `alterable = FAUX`
    (NT-ARCH §4bis.5). -/
theorem detruire_n_est_pas_alterer (R : Registre) (garde : Ligne → Bool) (P : List Page) (p : Page) (hp : p ∈ relire R garde P) :
    p ∈ P := by
  unfold relire at hp; split at hp
  · exact (List.mem_filter.mp hp).1
  · exact hp

/-- **Sur un support ineffaçable, rien ne finit**, quoi que décide le groupe. -/
theorem sur_un_support_ineffacable_rien_ne_finit (R : Registre) (garde : Ligne → Bool) (P : List Page) (h : R.effacable = false) :
    relire R garde P = P := by
  simp [relire, h]

/-- **Témoin discriminant** : le groupe ne garde rien ; une page part, celle sur laquelle un autre compte reste ; sur un support
    ineffaçable, les deux restent. -/
theorem relire_temoin_discriminant :
    (relire carnetType (fun _ => false) [⟨ligneType, false⟩, ⟨ligneType, true⟩]).length = 1
  ∧ (relire { carnetType with effacable := false } (fun _ => false) [⟨ligneType, false⟩, ⟨ligneType, true⟩]).length = 2 := by
  decide

/-! ## 7. Raccord à la règle 9 (PR-76) -/

/-- **La règle 9 a deux moitiés** : ne jamais refuser faute de registre (ici) ; décider sous une règle datée (PR-76). La première ne
    dépend pas de la date : une version sans date ne permet pas davantage de refuser à qui n'a pas de registre. -/
theorem sans_registre_n_est_jamais_un_motif (R : Registre) (l : Ligne) (h : l.cle = true) : entre R l = false := by
  simp [entre, dixRegles, regle9, h]

/-- **Les deux bornes du pouvoir se rejoignent** : un pouvoir sans terme enfreint la règle 5 ; une règle sans date ne permet pas de faire
    attendre (PR-76). Dans les deux cas, ce qui n'est pas daté n'autorise rien. -/
theorem ce_qui_n_est_pas_date_n_autorise_rien (l : Ligne) (hp : l.pouvoir = true) (ht : l.terme = none)
    (v : ProfRegPR76.Version) (hv : v.reviserLe = none) (t : Nat) (c : ProfRegPR76.Contestation) :
    regle5 l = false ∧ ProfRegPR76.suite v t c ≠ .attendre :=
  ⟨by simp [regle5, hp, ht], ProfRegPR76.sans_date_personne_n_attend v t c hv⟩

end ProfRegPR77
