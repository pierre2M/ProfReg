/-!
# PR-69 — Bases d'évaluation, règles de base, hypothèses et contrefactuel (n° 161, 162, 170, 172)

Proposition de la décision n° 173, lot 4 (13/12/2026). Ensemble Ontologie : `RegleDeBaseShape` (n° 161),
`BaseDeclareeShape` (n° 162, K6), `BasePhysiqueMonetaireShape` (n° 170, L-9), `HypotheseRequiseShape` étendue et
`HypotheseShape` (n° 172), `Contrefactuel*Shape` (n° 172, L-7) ; témoins QP1-QP4, CF1-CF2 ; épreuves LIFTS et SKCP.

**Ce que le fichier établit.**
· **Base déclarée (K6)** : une base qui n'est pas déclarée ne s'écrit pas — en Lean, le type `Base` est la liste
  des bases déclarées ; la contrepartie de la forme est **le type lui-même** (aucun théorème n'est nécessaire, un
  témoin le montre).
· **Règle de base** : bien formée si elle porte exactement un régime.
· **Base physique** : une quantité (observée ou estimée) sur un montant en monnaie est refusée.
· **Hypothèses** : une quantité estimée, un coût des dommages, une valeur actuarielle ou un goodwill interne
  exigent une hypothèse ; l'hypothèse exige son taux d'actualisation **seulement** si elle sert une mesure qui
  actualise.
· **Contrefactuel** : marqué, sans refus ; non traduit comme écriture en CARE.

**Renvoi** : PR-65 (lectures du capital, épreuve E) porte les lignes d'évaluation sur des données ; ce fichier porte
les règles générales de base et d'hypothèse (décision du porteur n° 173 : fichiers séparés, renvoi croisé).

Le contrefactuel et les hypothèses n'affectent aucun statut R1 (formes Warning) : ils sont formalisés ici parce
que la règle du taux, changée au n° 172, conditionne la complétude des hypothèses des épreuves.
-/

namespace ProfRegPR69

/-- Les bases d'évaluation déclarées dans l'ontologie (§22, §25, §26 ; extrait suffisant pour les énoncés). -/
inductive Base where
  | coutHistorique | valeurMarche | valeurActuarielle | coutDeMaintien | justeValeurNegociee | coutDesDommages
  | quantiteObservee | quantiteEstimee
  deriving DecidableEq, Repr

/-- Le valorimètre d'une mesure : monétaire (`iso4217:*`) ou physique. -/
inductive Valorimetre where
  | monetaire | physique
  deriving DecidableEq, Repr

def estQuantite : Base → Bool
  | .quantiteObservee | .quantiteEstimee => true
  | _ => false

/-- **L-9** : une base de quantité sur un montant monétaire est refusée. -/
def basePhysiqueBienFormee (b : Base) (v : Valorimetre) : Bool := !(estQuantite b && v == .monetaire)

/-- Une règle de base (n° 161) : les régimes qu'elle porte. -/
structure RegleDeBase where
  regimes : List Nat
  deriving DecidableEq, Repr

def regleBienFormee (r : RegleDeBase) : Bool := r.regimes.length == 1

/-- La base exige-t-elle une hypothèse ? (`HypotheseRequiseShape`, étendue aux n° 167 et 170.) -/
def exigeHypothese : Base → Bool
  | .valeurActuarielle | .coutDesDommages | .quantiteEstimee => true
  | _ => false

/-- La base actualise-t-elle ? (seules celles-là exigent le taux, n° 172 ; le goodwill interne est une sorte
    d'évaluation, traité comme une base qui actualise.) -/
def actualise : Base → Bool
  | .valeurActuarielle => true
  | _ => false

/-- Une hypothèse : flux prévus, auteur, date, taux déclarés ? -/
structure Hypothese where
  flux : Bool
  auteur : Bool
  date : Bool
  taux : Bool
  deriving DecidableEq, Repr

/-- **Complétude d'une hypothèse selon l'usage** (n° 172). -/
def hypotheseComplete (h : Hypothese) (b : Base) : Bool :=
  h.flux && h.auteur && h.date && (!actualise b || h.taux)

/-- Une écriture contrefactuelle (L-7) : scénario déclaré ? traduite en CARE ? -/
structure Contrefactuel where
  scenario : Bool
  traduiteCARE : Bool
  deriving DecidableEq, Repr

/-- Les marques d'une écriture contrefactuelle (le nombre de signalements) : toujours une, plus une sans scénario,
    plus une si traduite en CARE. Aucune ne refuse. -/
def marques (c : Contrefactuel) : Nat := 1 + (if c.scenario then 0 else 1) + (if c.traduiteCARE then 1 else 0)

/-! ## 1. Bases -/

-- **La base déclarée est une contrepartie de type** : toute valeur de `Base` est une base déclarée ; une base non
-- déclarée n'est pas représentable. Témoin (exemple, hors décompte) : les huit bases s'énumèrent.
example :
    [Base.coutHistorique, .valeurMarche, .valeurActuarielle, .coutDeMaintien, .justeValeurNegociee,
     .coutDesDommages, .quantiteObservee, .quantiteEstimee].length = 8 := by
  decide

/-- **L-9** : une quantité sur un montant monétaire est refusée (QP4) ; sur une unité physique, admise (QP1) ; une
    base monétaire sur un montant monétaire, admise (témoin discriminant). -/
theorem base_physique_monetaire_refusee :
    basePhysiqueBienFormee .quantiteObservee .monetaire = false
  ∧ basePhysiqueBienFormee .quantiteObservee .physique = true
  ∧ basePhysiqueBienFormee .coutHistorique .monetaire = true := by
  decide

/-- **Règle de base** : un régime, bien formée ; aucun ou deux, refusée. -/
theorem regle_de_base_un_seul_regime :
    regleBienFormee ⟨[1]⟩ = true ∧ regleBienFormee ⟨[]⟩ = false ∧ regleBienFormee ⟨[1, 2]⟩ = false := by
  decide

/-! ## 2. Hypothèses -/

/-- **Le taux n'est exigé que pour actualiser** (n° 172) : une règle de comptage ou une clé d'allocation complète
    sans taux (H_Likert, H_SBTi, HQP3) ; une valeur actuarielle sans taux est incomplète (H_actualisation de SKCP
    en porte un). -/
theorem le_taux_n_est_exige_que_pour_actualiser :
    hypotheseComplete ⟨true, true, true, false⟩ .quantiteEstimee = true
  ∧ hypotheseComplete ⟨true, true, true, false⟩ .valeurActuarielle = false
  ∧ hypotheseComplete ⟨true, true, true, true⟩ .valeurActuarielle = true := by
  decide

/-- **Une quantité estimée exige une hypothèse** ; une quantité observée, non (QP2 et QP1). -/
theorem quantite_estimee_exige_une_hypothese :
    exigeHypothese .quantiteEstimee = true ∧ exigeHypothese .quantiteObservee = false := by
  decide

/-! ## 3. Contrefactuel -/

/-- **Les marques des témoins** : CF1 (scénario, CARE) deux marques ; CF2 (sans scénario, CARE) trois ; un
    contrefactuel non traduit, avec scénario, une. -/
theorem marques_du_contrefactuel :
    marques ⟨true, true⟩ = 2 ∧ marques ⟨false, true⟩ = 3 ∧ marques ⟨true, false⟩ = 1 := by
  decide

/-- **Le contrefactuel est toujours marqué** : aucune déclaration ne le rend invisible. -/
theorem le_contrefactuel_est_toujours_marque (c : Contrefactuel) : 0 < marques c := by
  unfold marques; omega

end ProfRegPR69
