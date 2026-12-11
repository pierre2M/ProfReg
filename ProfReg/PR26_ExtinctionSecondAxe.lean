/-
  ProfReg — PR-26 — Le second axe d'extinction
  [VERSÉ AU PROGRAMME LE 28/09/2026 — décision de porteur D-12]
  =====================================================================================
  Source : NT-ARCH §4bis (décision de porteur du 21 septembre 2026 ; A-T-7 et A-T-8
  du 26 septembre 2026). Audit du 26 septembre 2026.

  STATUT. Écrit le 26/09 comme proposition ; **versé le 28/09 (D-12)**. Le second axe
  reste procédural pour tout ce que ce modèle ne couvre pas (la trace, §4bis.5 ; la
  qualité des interprètes) ; ce fichier en formalise les **conditions de bonne
  formation** et les **non-implications**. Complété le 28/09 par la règle D-9b
  (une dette AX-2 ne s'inscrit jamais en `ETEINTE`).

  Ce que le fichier établit (classe ProfReg : bonne formation et non-implications) :
    (1) le silence ne solde rien — `NONDECLARE` n'est jamais une extinction ;
    (2) la lecture paresseuse du quart lemme est refusée : deux prises contraires,
        chacune avec interprète et régime, ne suffisent pas sans le tiers lemme (4 → 3) ;
    (3) l'axe est orthogonal à la trajectoire d'attribution (`StatutDette` de V4,
        importé et NON modifié) — c'est la garde de NT-ARCH §4bis.2, rendue calculable ;
    (4) l'extinction par le seul débiteur est bien formée ET marquée : marqueur, jamais
        sanction (R0-bis) ;
    (5) une extinction bien formée n'exige pas une réalisation vérifiée — ce qui est
        cohérent avec PR-11 depuis D-9a (28/09) : NC porte sur l'extinction par exécution ;
    (6) le tiers lemme exige un critère de résolution (`tiers_lemme_sans_critere_mal_forme`) ;
    (7) [D-9b, 28/09] une dette AX-2 ne s'inscrit jamais en `ETEINTE`, et le quart lemme
        lui reste ouvert.

  Ce que le fichier n'établit pas : ni que les valeurs 3 et 4 prouvent une logique non
  bivalente (A-T-8 : homologues mondains), ni qu'une extinction est juste, ni que la
  trace demeure (§4bis.5, hors modèle).

  RÉVISION — DÉCISION N° 85 (07/12/2026, table de fidélité PR-23 / PR-26 / PR-39)
  (26.2) une prise porte son **sens** (`eteinte`) : le lemme 4 exige deux prises
         complètes **de sens contraires** ; aux lemmes 1 et 2, la prise est du bon sens ;
  (26.3) le tiers lemme n'atteste que s'il est lui-même formé (interprète et critère) ;
         l'antériorité est portée par l'historique transmis `[CONVENTION D'APPEL
         DÉCLARÉE]` : `hist` désigne les inscriptions antérieures ;
  (26.5) le régime est celui de PR-12 (`ProfRegPR12.Regime`, déclaré comme en PR-12) ;
         le signal `[CONFUSION DES DEUX DETTES]` est calculé sur l'inscription ;
  (26.8) une `ETEINTE` exige son **mode** (ce qui rend D-9a opérant : NC porte sur
         l'extinction par exécution) ; `realisationVerifiee` reste une **étiquette** :
         rien ne vérifie ici la réalisation ;
  (marqueurs) `[EXTINCTION SANS INTERPRÈTE]` et `[CONFUSION DES DEUX DETTES]` sont
         produits, et se lèvent exactement sur leur défaut.

  Lean 4, sans Mathlib. Aucune égalité de `String` n'est décidée par `simp`.
-/
import ProfReg.Primitives
import ProfReg.PR12_NonConfusionDettes

namespace ProfRegPR26

open ProfReg

/-! ## 1. Le modèle -/

/-- Les quatre lemmes (ordre de Yamauchi) et le hors-tétralemme. -/
inductive EtatExtinction where
  | eteinte                -- lemme 1
  | nonEteinte             -- lemme 2
  | indecidableAtteste     -- lemme 3 — homologue mondain (A-T-8)
  | eteinteEtNonEteinte    -- lemme 4 — pluralité de rapports déclarée
  | nonDeclare             -- hors tétralemme : refuse, n'autorise pas
  deriving DecidableEq, Repr

/-- Le mode par lequel ce qui était dû cesse de l'être (§4bis.2 : « remise,
    prescription, disparition de l'objet » à côté de l'exécution). -/
inductive ModeExtinction where
  | realisationVerifiee
  | remise
  | prescription
  | disparitionObjet
  deriving DecidableEq, Repr

/-- Une prise d'interprète : qui constate, sous quel régime, et dans quel **sens**
    (`eteinte = true` : l'interprète constate l'extinction ; `false` : la
    non-extinction — décision n° 85). `none` = non renseigné. -/
structure Prise where
  interprete : Option String
  regime     : Option String
  eteinte    : Bool
  deriving Repr

/-- Une inscription sur l'axe d'extinction d'une obligation. -/
structure Inscription where
  obligation        : Nat
  statutAttribution : StatutDette            -- axe de §4, importé, inchangé
  etat              : EtatExtinction
  prises            : List Prise              -- lemmes 1 et 2 : une ; lemme 4 : deux
  critereResolution : Option String           -- exigé au lemme 3
  ecritureAppariee  : Bool                    -- lemme 1 : écriture §8.5.2 (ex. D− ↔ C− + e)
  mode              : Option ModeExtinction
  declareNonDecidableSousRegimeUnique : Bool  -- seconde branche de la dépendance 4 → 3
  interpreteEstSeulDebiteur : Bool
  concernesTiennentLeMiroir : Bool
  /-- Le régime de l'obligation, **déclaré comme en PR-12** (`A2` : héritée,
      renouvelée, sans créancier apte à donner quittance ; `A3` ; `nonDeclare`).
      Remplace le booléen `regimeA2` (décision n° 85). -/
  regime : ProfRegPR12.Regime
  deriving Repr

def priseRenseignee (p : Prise) : Bool := p.interprete.isSome && p.regime.isSome

/-- Le régime de l'inscription est-il AX-2 ? -/
def estA2 (i : Inscription) : Bool := decide (i.regime = ProfRegPR12.Regime.A2)

/-- Le lemme 3 a-t-il été attesté sur la même obligation, dans l'historique ? Seule
    une inscription **formée** atteste : interprète et critère de résolution
    (décision n° 85). `hist` désigne les inscriptions antérieures `[CONVENTION
    D'APPEL DÉCLARÉE]`. -/
def tiersAtteste (hist : List Inscription) (o : Nat) : Bool :=
  hist.any (fun i => i.obligation == o && i.etat == EtatExtinction.indecidableAtteste
    && i.prises.any (fun p => p.interprete.isSome) && i.critereResolution.isSome)

/-- **Bonne formation**, table de §4bis.3, lue sur l'inscription et son historique. -/
def BienFormee (hist : List Inscription) (i : Inscription) : Bool :=
  match i.etat with
  | EtatExtinction.eteinte =>
      i.ecritureAppariee && i.mode.isSome
        && (i.prises.any (fun p => priseRenseignee p && p.eteinte)) && !estA2 i
  | EtatExtinction.nonEteinte =>
      i.prises.any (fun p => p.interprete.isSome && !p.eteinte)
  | EtatExtinction.indecidableAtteste =>
      i.prises.any (fun p => p.interprete.isSome) && i.critereResolution.isSome
  | EtatExtinction.eteinteEtNonEteinte =>
      i.prises.any (fun p => priseRenseignee p && p.eteinte)
        && i.prises.any (fun p => priseRenseignee p && !p.eteinte)
        && (tiersAtteste hist i.obligation || i.declareNonDecidableSousRegimeUnique)
  | EtatExtinction.nonDeclare => true    -- état du registre, toujours inscriptible

/-- Ce que le registre compte comme éteint : le seul lemme 1. -/
def compteEteinte (i : Inscription) : Bool := i.etat == EtatExtinction.eteinte

/-- Marqueur A-T-7 : `[EXTINCTION DÉCLARÉE PAR LE SEUL DÉBITEUR]`. -/
def marqueurSeulDebiteur (i : Inscription) : Bool :=
  i.etat == EtatExtinction.eteinte
    && i.statutAttribution == StatutDette.attribuee
    && i.interpreteEstSeulDebiteur
    && !i.concernesTiennentLeMiroir

/-- **`[CONFUSION DES DEUX DETTES]`, calculé** (patron de PR-12) : une extinction
    `ETEINTE` sur une obligation de régime AX-2. -/
def marqueurConfusionExtinction (i : Inscription) : Bool :=
  (i.etat == EtatExtinction.eteinte) && estA2 i

/-- **`[EXTINCTION SANS INTERPRÈTE]`** : une inscription d'extinction (hors
    `NONDECLARE`) dont aucune prise ne nomme d'interprète. Marqueur, jamais sanction. -/
def marqueurExtinctionSansInterprete (i : Inscription) : Bool :=
  !(i.etat == EtatExtinction.nonDeclare) && !(i.prises.any (fun p => p.interprete.isSome))

/-! ## 2. Témoins -/

/-- Prise au régime CARE : la dette n'est **pas** éteinte. -/
def priseA : Prise := { interprete := some "interprete-1", regime := some "CARE", eteinte := false }
/-- Prise au régime comptable : la dette **est** éteinte. -/
def priseB : Prise := { interprete := some "interprete-2", regime := some "PCG", eteinte := true }

def base : Inscription :=
  { obligation := 1, statutAttribution := StatutDette.attribuee
  , etat := EtatExtinction.nonDeclare, prises := [], critereResolution := none
  , ecritureAppariee := false, mode := none
  , declareNonDecidableSousRegimeUnique := false
  , interpreteEstSeulDebiteur := false, concernesTiennentLeMiroir := false
  , regime := ProfRegPR12.Regime.nonDeclare }

/-! ## 3. Théorèmes -/

/-- **(1) Le silence ne solde rien.** Quel que soit l'historique, une inscription
    `nonDeclare` est inscriptible et ne compte jamais comme extinction. -/
theorem le_silence_ne_solde_rien (hist : List Inscription) (i : Inscription)
    (h : i.etat = EtatExtinction.nonDeclare) :
    BienFormee hist i = true ∧ compteEteinte i = false := by
  simp [BienFormee, compteEteinte, h]

/-- **(2) La lecture paresseuse du quart lemme est refusée.** Il existe une inscription
    au lemme 4 portant deux prises contraires complètes (interprète et régime chacune),
    qui n'est pas bien formée : sans tiers lemme attesté ni déclaration de
    non-décidabilité sous régime unique, « deux régimes divergent » ne suffit pas. -/
theorem deux_regimes_divergents_ne_suffisent_pas :
    ∃ i : Inscription,
      i.etat = EtatExtinction.eteinteEtNonEteinte
      ∧ (i.prises.filter priseRenseignee).length = 2
      ∧ BienFormee [] i = false :=
  ⟨{ base with etat := EtatExtinction.eteinteEtNonEteinte, prises := [priseA, priseB] },
   rfl, by decide, by decide⟩

/-- **(2′) … et le tiers lemme attesté suffit à la rendre bien formée.** La dépendance
    4 → 3 est donc une condition effective, non décorative. -/
theorem le_tiers_atteste_leve_le_refus :
    ∃ (h : Inscription) (i : Inscription),
      h.etat = EtatExtinction.indecidableAtteste
      ∧ BienFormee [] h = true
      ∧ i.etat = EtatExtinction.eteinteEtNonEteinte
      ∧ BienFormee [h] i = true :=
  ⟨{ base with etat := EtatExtinction.indecidableAtteste, prises := [priseA]
             , critereResolution := some "constat de terrain des concernés" },
   { base with etat := EtatExtinction.eteinteEtNonEteinte, prises := [priseA, priseB] },
   rfl, by decide, rfl, by decide⟩

/-- **(3) L'axe d'extinction est orthogonal à la trajectoire d'attribution.**
    Une obligation **non attribuée** peut être éteinte de façon bien formée (remise),
    et une obligation **attribuée** peut rester non éteinte. `StatutDette` et
    `transition_valide` sont importés de `Primitives.lean` sans modification :
    c'est la garde de NT-ARCH §4bis.2, vérifiée par compilation. -/
theorem l_extinction_ne_depend_pas_de_l_attribution :
    (∃ i : Inscription, i.statutAttribution = StatutDette.nonAttribuee
        ∧ BienFormee [] i = true ∧ compteEteinte i = true)
    ∧ (∃ i : Inscription, i.statutAttribution = StatutDette.attribuee
        ∧ BienFormee [] i = true ∧ compteEteinte i = false) :=
  ⟨⟨{ base with statutAttribution := StatutDette.nonAttribuee
              , etat := EtatExtinction.eteinte, prises := [priseB]
              , ecritureAppariee := true, mode := some ModeExtinction.remise },
    rfl, by decide, by decide⟩,
   ⟨{ base with etat := EtatExtinction.nonEteinte, prises := [priseA] },
    rfl, by decide, by decide⟩⟩

/-- **(3′) La machine de §4 n'est pas touchée** : l'extinction ne change rien à la
    règle d'accès au niveau CRITIQUE. `[GARDE DE NON-RÉGRESSION — VRAIE PAR
    CONSTRUCTION, DÉCLARÉE]` (NT-ARCH §8ter-bis, R-5) ; artefacts gardés : le champ
    `statutAttribution` de PR-26 et `transition_valide` (V4). Énoncé volontairement minimal — il est vrai par
    construction (aucun terme de l'axe d'extinction n'entre dans `transition_valide`) ;
    son rôle est d'échouer à compiler si une révision future les couplait. -/
theorem la_machine_d_attribution_ignore_l_extinction (i : Inscription)
    (h : i.statutAttribution = StatutDette.nonAttribuee) :
    ¬ transition_valide i.statutAttribution NiveauRIA.critique := by
  rw [h]; exact id

/-- **(4) Seul débiteur : bien formée et marquée.** Le marqueur n'est pas un refus. -/
theorem seul_debiteur_bien_forme_mais_marque :
    ∃ i : Inscription, BienFormee [] i = true ∧ marqueurSeulDebiteur i = true
      ∧ compteEteinte i = true :=
  ⟨{ base with etat := EtatExtinction.eteinte, prises := [priseB]
             , ecritureAppariee := true, mode := some ModeExtinction.realisationVerifiee
             , interpreteEstSeulDebiteur := true },
   by decide, by decide, by decide⟩

/-- **(4′) Le miroir tenu par les concernés lève le marqueur**, sans rien changer à la
    bonne formation.

    `[LECTURE — D-13]` Dépliage de `marqueurSeulDebiteur`, licite (R-2) : le
    marqueur est levé par `seul_debiteur_bien_forme_mais_marque`. Ce n'est pas une
    garde : une seule définition y intervient (R-5 v). -/
theorem le_miroir_des_concernes_leve_le_marqueur (i : Inscription)
    (h : i.concernesTiennentLeMiroir = true) : marqueurSeulDebiteur i = false := by
  simp [marqueurSeulDebiteur, h]

/-- **(5) Une extinction bien formée n'exige pas une réalisation vérifiée.**
    C'est ce que §4bis.2 admet (remise, prescription) — et ce que PR-11
    `seule_la_realisation_eteint` exclut dans son propre modèle. Les deux fichiers
    compilent ensemble : ils ne se contredisent pas **en Lean**, ils modélisent deux
    règles différentes sous le même mot. ~~`[INCOHÉRENCE INTER-DOCUMENTS — niveau 2]`~~
    [D-9a, 28/09 — tranché par le porteur : NC porte sur l'extinction **par exécution** ;
    la remise relève du second axe. Ce théorème en est désormais l'appui, non l'objection.] -/
theorem une_extinction_bien_formee_peut_etre_une_remise :
    ∃ i : Inscription, BienFormee [] i = true ∧ compteEteinte i = true
      ∧ i.mode = some ModeExtinction.remise :=
  ⟨{ base with etat := EtatExtinction.eteinte, prises := [priseB]
             , ecritureAppariee := true, mode := some ModeExtinction.remise },
   by decide, by decide, rfl⟩

/-- **(6) Le tiers lemme exige un critère de résolution** (la cruche « pas maintenant
    dans la maison » : on dit à quelle condition on ira en chercher une). -/
theorem tiers_lemme_sans_critere_mal_forme :
    ∃ i : Inscription, i.etat = EtatExtinction.indecidableAtteste
      ∧ i.prises.any (fun p => p.interprete.isSome) = true
      ∧ BienFormee [] i = false :=
  ⟨{ base with etat := EtatExtinction.indecidableAtteste, prises := [priseA] },
   rfl, by decide, by decide⟩

/-! ## 4. La règle D-9b — AX-2 et le second axe (28/09/2026) -/

/-- **(7) Une dette AX-2 ne s'inscrit jamais en `ETEINTE`.** Quel que soit
    l'historique, et même avec une écriture appariée et une prise complète :
    ce qu'AX-2 pose comme non soldable ne se solde pas par une inscription.
    (NT-ARCH §4bis.3, règle D-9b ; condition de réfutation (iii) de §4bis.7.) -/
theorem une_dette_A2_ne_s_eteint_jamais (hist : List Inscription) (i : Inscription)
    (hA2 : i.regime = ProfRegPR12.Regime.A2) (hE : i.etat = EtatExtinction.eteinte) :
    BienFormee hist i = false := by
  simp [BienFormee, estA2, hE, hA2]

/-- **(7′) … et le quart lemme lui reste ouvert : c'est son régime ordinaire.**
    Une dette AX-2, éteinte au régime comptable et non éteinte au régime CARE, est
    bien formée au lemme 4 dès que le tiers lemme a été attesté (dépendance 4 → 3).
    La règle D-9b n'est donc pas un simple refus : elle donne à AX-2 une écriture. -/
theorem le_quart_lemme_est_le_regime_de_A2 :
    ∃ (h : Inscription) (i : Inscription),
      i.regime = ProfRegPR12.Regime.A2
      ∧ i.etat = EtatExtinction.eteinteEtNonEteinte
      ∧ BienFormee [h] i = true :=
  ⟨{ base with etat := EtatExtinction.indecidableAtteste, prises := [priseA]
             , critereResolution := some "constat de terrain des concernés"
             , regime := ProfRegPR12.Regime.A2 },
   { base with etat := EtatExtinction.eteinteEtNonEteinte, prises := [priseA, priseB]
             , regime := ProfRegPR12.Regime.A2 },
   rfl, rfl, by decide⟩

/-! ## 5. Décision n° 85 — sens des prises, tiers lemme formé, mode, marqueurs

Témoins nommés (une ligne par structure : aucune instance n'est coupée). -/

/-- Lemme 4, deux prises de même sens (éteinte), non-décidabilité déclarée. -/
def quartMemeSens : Inscription :=
  { base with etat := EtatExtinction.eteinteEtNonEteinte, prises := [priseB, priseB], declareNonDecidableSousRegimeUnique := true }
/-- Lemme 4, deux prises de sens contraires, non-décidabilité déclarée. -/
def quartContraire : Inscription :=
  { base with etat := EtatExtinction.eteinteEtNonEteinte, prises := [priseA, priseB], declareNonDecidableSousRegimeUnique := true }
/-- Lemme 1 avec une prise de non-extinction. -/
def eteinteMauvaisSens : Inscription :=
  { base with etat := EtatExtinction.eteinte, prises := [priseA], ecritureAppariee := true, mode := some ModeExtinction.remise }
/-- Lemme 1 avec une prise d'extinction (remise). -/
def eteinteBonSens : Inscription :=
  { base with etat := EtatExtinction.eteinte, prises := [priseB], ecritureAppariee := true, mode := some ModeExtinction.remise }
/-- Tiers lemme sans critère de résolution (mal formé). -/
def tiersSansCritere : Inscription :=
  { base with etat := EtatExtinction.indecidableAtteste, prises := [priseA] }
/-- Tiers lemme formé (interprète et critère). -/
def tiersForme : Inscription :=
  { base with etat := EtatExtinction.indecidableAtteste, prises := [priseA], critereResolution := some "constat de terrain des concernés" }
/-- Lemme 4, prises contraires, sans déclaration : dépend du tiers lemme. -/
def quartSansDeclaration : Inscription :=
  { base with etat := EtatExtinction.eteinteEtNonEteinte, prises := [priseA, priseB] }
/-- Extinction (remise) d'une dette de régime AX-2. -/
def eteinteA2 : Inscription :=
  { eteinteBonSens with regime := ProfRegPR12.Regime.A2 }
/-- Extinction (remise) d'une dette de régime AX-3. -/
def eteinteA3 : Inscription :=
  { eteinteBonSens with regime := ProfRegPR12.Regime.A3 }
/-- Une prise sans interprète. -/
def priseSansInterprete : Prise :=
  { interprete := none, regime := some "CARE", eteinte := false }
/-- Non-extinction inscrite sans interprète. -/
def nonEteinteSansInterprete : Inscription :=
  { base with etat := EtatExtinction.nonEteinte, prises := [priseSansInterprete] }
/-- Non-extinction inscrite avec interprète. -/
def nonEteinteAvecInterprete : Inscription :=
  { base with etat := EtatExtinction.nonEteinte, prises := [priseA] }

/-- **(8) Deux prises de même sens ne font pas le quart lemme**, même avec la
    non-décidabilité déclarée : le lemme 4 exige des prises **contraires** (26.2). -/
theorem deux_prises_de_meme_sens_ne_font_pas_le_quart_lemme :
    BienFormee [] quartMemeSens = false ∧ BienFormee [] quartContraire = true := by
  decide

/-- **(9) Une prise de non-extinction n'éteint pas** : au lemme 1, la prise doit
    constater l'extinction (26.2). -/
theorem une_prise_de_non_extinction_n_eteint_pas :
    BienFormee [] eteinteMauvaisSens = false ∧ BienFormee [] eteinteBonSens = true := by
  decide

/-- **(10) Un tiers lemme mal formé n'atteste rien** : sans critère de résolution,
    il ne lève pas le refus du quart lemme (26.3). -/
theorem un_tiers_lemme_mal_forme_n_atteste_rien :
    BienFormee [tiersSansCritere] quartSansDeclaration = false
    ∧ BienFormee [tiersForme] quartSansDeclaration = true := by
  decide

/-- **(11) Sans mode, pas d'extinction bien formée** (26.8) : quel que soit
    l'historique. C'est ce qui rend D-9a opérant. -/
theorem sans_mode_pas_d_extinction_bien_formee (hist : List Inscription) (i : Inscription)
    (hE : i.etat = EtatExtinction.eteinte) (hM : i.mode = none) :
    BienFormee hist i = false := by
  simp [BienFormee, hE, hM]

/-- **(12) Le signal de confusion se lève exactement** sur une `ETEINTE` de régime
    AX-2 (patron de PR-12, `le_signal_se_leve_exactement_sur_la_confusion`). -/
theorem le_marqueur_de_confusion_se_leve_exactement (i : Inscription) :
    marqueurConfusionExtinction i = true ↔
      ((i.etat == EtatExtinction.eteinte) = true ∧ i.regime = ProfRegPR12.Regime.A2) := by
  unfold marqueurConfusionExtinction estA2
  cases h1 : (i.etat == EtatExtinction.eteinte) <;> simp

/-- **Témoin discriminant** (R-7) du signal de confusion : même extinction, régime
    AX-2 marqué et mal formé ; régime AX-3 non marqué et bien formé. -/
theorem confusion_extinction_temoin_discriminant :
    marqueurConfusionExtinction eteinteA2 = true ∧ BienFormee [] eteinteA2 = false
    ∧ marqueurConfusionExtinction eteinteA3 = false ∧ BienFormee [] eteinteA3 = true := by
  decide

/-- **(13) `[EXTINCTION SANS INTERPRÈTE]` se lève exactement** sur une inscription
    d'extinction sans aucun interprète (patron de PR-31). -/
theorem le_marqueur_d_extinction_sans_interprete_se_leve_exactement (i : Inscription) :
    marqueurExtinctionSansInterprete i = true ↔
      ((i.etat == EtatExtinction.nonDeclare) = false
        ∧ i.prises.any (fun p => p.interprete.isSome) = false) := by
  unfold marqueurExtinctionSansInterprete
  cases h1 : (i.etat == EtatExtinction.nonDeclare) <;>
    cases h2 : (i.prises.any (fun p => p.interprete.isSome)) <;> simp

/-- **Témoin discriminant** (R-7) : même inscription, sans interprète marquée et
    mal formée ; avec interprète, ni marquée ni mal formée. Marqueur, jamais sanction. -/
theorem sans_interprete_marque_temoin_discriminant :
    marqueurExtinctionSansInterprete nonEteinteSansInterprete = true
    ∧ BienFormee [] nonEteinteSansInterprete = false
    ∧ marqueurExtinctionSansInterprete nonEteinteAvecInterprete = false
    ∧ BienFormee [] nonEteinteAvecInterprete = true := by
  decide

end ProfRegPR26
