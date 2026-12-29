/-
PR-65 — Lectures du capital sur un même journal (décision n° 160, D-q1, D-q4). Épreuve E.

Source : Richard J., Bensadon D., Rambaud A., *Comptabilité financière*, 11e éd., Dunod, 2018, ch. 17 §1
(entreprise E, bilans 1 à 8, p. 279-284). Ensemble Ontologie : `test_epreuve_E/coder_entrepriseE.py`.

Ce que le fichier établit, sur les données de l'épreuve seulement (`decide` sur des entiers) :
· les disponibilités ne dépendent que des écritures de la couche M, communes aux lectures : elles
  sont identiques en modèle 1 et en modèle 2 (110 000 ; 249 755) ;
· le capital du modèle 2 au début de la période 1 (310 000) ne se retrouve pas sans la ligne
  d'évaluation du goodwill interne : une lecture de modèle 2 n'est pas reconstituable depuis la seule
  couche M (témoin discriminant) ;
· les résultats des deux lectures (10 000 et 31 000 ; 15 730 et 24 805) sont retrouvés.

Ce qu'il n'établit pas : aucun énoncé général sur les journaux ; le raccord à L2
(`RegistreComptableAugmente`, `CompatibleExtension`) n'est PAS fait `[LACUNE — à instruire par le porteur]`.
`[VERSEMENT NON COMPILÉ — à compiler par le porteur]`

**Renvoi (n° 173)** : les règles générales de base d'évaluation et d'hypothèse (base physique, règle de base, taux
d'actualisation exigé seulement pour actualiser) sont dans PR-69 ; ce fichier reste celui des données de l'épreuve E.
-/
namespace ProfRegPR65

/-- Poste de bilan touché par une ligne. -/
inductive Poste where
  | goodwill | immobilisations | creances | disponibilites | dettes | capital | resultat
  deriving DecidableEq, Repr

/-- Une ligne traduite : date (en demi-périodes : 0 début, 2 fin P1, 3 vente, 4 fin P2), débit, crédit, montant. -/
structure Ligne where
  date   : Nat
  debit  : Poste
  credit : Poste
  m      : Int
  deriving DecidableEq, Repr

/-- Les écritures de la couche M au montant commun (E01-E06, E13-E16). -/
def coucheM : List Ligne :=
  [ ⟨0, .disponibilites, .capital, 300000⟩, ⟨0, .immobilisations, .disponibilites, 300000⟩
  , ⟨2, .creances, .resultat, 170000⟩, ⟨2, .disponibilites, .creances, 170000⟩
  , ⟨2, .resultat, .dettes, 60000⟩, ⟨2, .dettes, .disponibilites, 60000⟩
  , ⟨4, .creances, .resultat, 199755⟩, ⟨4, .disponibilites, .creances, 199755⟩
  , ⟨4, .resultat, .dettes, 60000⟩, ⟨4, .dettes, .disponibilites, 60000⟩ ]

/-- Lecture modèle 1 : consommation au coût, clôture, écart d'acquisition au prix, amortissement. -/
def propresM1 : List Ligne :=
  [ ⟨2, .resultat, .immobilisations, 100000⟩, ⟨3, .resultat, .capital, 10000⟩
  , ⟨3, .goodwill, .capital, 48050⟩, ⟨4, .resultat, .immobilisations, 100000⟩, ⟨4, .resultat, .goodwill, 24025⟩ ]

/-- Lecture modèle 2 : lignes d'évaluation (goodwill interne, externe, dépréciation) et consommation actuarielle. -/
def propresM2 : List Ligne :=
  [ ⟨0, .goodwill, .capital, 10000⟩, ⟨2, .goodwill, .resultat, 1000⟩, ⟨2, .resultat, .immobilisations, 80000⟩
  , ⟨3, .resultat, .capital, 31000⟩, ⟨3, .goodwill, .capital, 17050⟩
  , ⟨4, .resultat, .immobilisations, 99000⟩, ⟨4, .resultat, .goodwill, 15950⟩ ]

/-- Les lignes d'évaluation du modèle 2 (D-q4), séparées de la consommation. -/
def evaluationsM2 : List Ligne := propresM2.filter (fun l => l.debit == .goodwill || l.credit == .goodwill)

/-- Solde d'un poste à une date (actif : débit − crédit ; passif : crédit − débit). -/
def solde (ls : List Ligne) (d : Nat) (p : Poste) : Int :=
  let s := (ls.filter (fun l => l.date ≤ d)).foldl
    (fun acc l => acc + (if l.debit == p then l.m else 0) - (if l.credit == p then l.m else 0)) 0
  match p with
  | .dettes | .capital | .resultat => -s
  | _ => s

def lectureM1 := coucheM ++ propresM1
def lectureM2 := coucheM ++ propresM2

/-- **Les disponibilités commutent** : identiques dans les deux lectures, à chaque date. -/
theorem les_disponibilites_commutent :
    [0, 2, 3, 4].all (fun d => solde lectureM1 d .disponibilites == solde lectureM2 d .disponibilites) = true
  ∧ solde lectureM1 2 .disponibilites = 110000 ∧ solde lectureM1 4 .disponibilites = 249755 := by
  decide

/-- **Les bilans du manuel sont retrouvés** (bilans 1, 2, 4, 5, 7, 8 ; capital après vente, bilans 3 et 6). -/
theorem bilans_retrouves :
    solde lectureM2 0 .capital = 310000 ∧ solde lectureM2 2 .resultat = 31000 ∧ solde lectureM2 2 .goodwill = 11000
  ∧ solde lectureM1 0 .capital = 300000 ∧ solde lectureM1 2 .resultat = 10000
  ∧ solde lectureM1 3 .capital = 358050 ∧ solde lectureM2 3 .capital = 358050
  ∧ solde lectureM1 4 .resultat = 15730 ∧ solde lectureM2 4 .resultat = 24805
  ∧ solde lectureM2 4 .goodwill = 12100 ∧ solde lectureM1 4 .goodwill = 24025 := by
  decide

/-- **Témoin discriminant (D-q4)** : sans ses lignes d'évaluation, la lecture de modèle 2 ne retrouve
    pas son capital ; avec elles, si. -/
theorem le_modele_2_exige_ses_lignes_d_evaluation :
    solde (coucheM ++ propresM2.filter (fun l => !(evaluationsM2.contains l))) 0 .capital ≠ 310000
  ∧ solde lectureM2 0 .capital = 310000 := by
  decide

end ProfRegPR65
