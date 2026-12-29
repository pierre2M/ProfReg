import ProfReg.PR29_TableArites
/-!
# PR-66 — Règles de bonne formation en amont de la table (décisions n° 167 et n° 172)

Proposition de la décision n° 173, lot 1 (13/12/2026). Ensemble Ontologie : `mrc-pced-shapes.ttl`,
`ReclassementFonctionShape` (n° 167) et `CompensationStockDetteShape` (n° 172) ; témoins `I_recl_e`, `I_recl_d`
(épreuve Gbego), `T23b`, `K172a`, `L1_netting` (épreuve LIFTS) ; `T06` reste le témoin de lacune.

**Ce que le fichier établit.** Deux règles de l'ontologie refusent une écriture **sans** que la table la
condamne : le reclassement de fonction (`e ↔ e`, `d ↔ d`) et la compensation simple stock/dette (`D− ↔ P−`).
PR-29 continue de lire ces couples comme des **lacunes** de la table (arbitrage A8) ; la règle porte sur la
manière d'écrire, non sur la paire. Le fichier compose les deux niveaux en un **verdict** et démontre :
· que la composition rend le verdict de l'ontologie sur les témoins (refusée, en attente, admise) ;
· qu'aucune règle amont ne refuse une paire simple **admise** par la table (garde) — l'argument des n° 167 et
  172, jusqu'ici affirmé dans un encadré, devient un énoncé vérifié ;
· que le témoin de lacune ouvert après la n° 172 est le composite retiré `D− ↔ C− + e` (D-i5).

**Ce qu'il n'établit pas.** Le règlement composite `P− + D− ↔ P+ + C−`, vers lequel la règle renvoie, ne
s'écrit pas dans `EcritureObservee` (un seul typage côté A) : comme les autres composites (PR-29 §7), il n'est
pas contrôlé ici. `[CHANGEMENT DE BASE TRACÉ — n° 172 : le témoin de lacune passe de D− ↔ P− à D− ↔ C− + e]`
-/

namespace ProfRegPR66

open SondePCEDed ProfRegPR29

/-- Les deux motifs de refus placés en amont de la table. -/
inductive MotifAmont where
  /-- n° 167 (L-1) : un changement de fonction écrit comme un mouvement. -/
  | reclassementFonction
  /-- n° 172 : un stock et une dette qui disparaissent ensemble, sans destinataire. -/
  | compensationStockDette
  deriving DecidableEq, Repr

/-- Le motif amont d'une écriture observée, s'il y en a un. -/
def motifAmont (e : EcritureObservee) : Option MotifAmont :=
  if (e.a == Prim.e° && e.b == [Prim.e°]) || (e.a == Prim.d° && e.b == [Prim.d°]) then
    some .reclassementFonction
  else if (e.a == Prim.D⁻ && e.b == [Prim.P⁻]) || (e.a == Prim.P⁻ && e.b == [Prim.D⁻]) then
    some .compensationStockDette
  else none

/-- Bien formée en amont : aucun motif de refus. -/
def bienFormeeAmont (e : EcritureObservee) : Bool := (motifAmont e).isNone

/-- Le verdict de l'ontologie (`statut_r1` de `valider.py`). -/
inductive Verdict where
  | admise | enAttente | refusee
  deriving DecidableEq, Repr

/-- La table d'abord (statut au 11/12, après la n° 162 — la table n'a pas changé depuis), la règle amont ensuite. -/
def verdict (e : EcritureObservee) : Verdict :=
  match statutPaire1112b e, bienFormeeAmont e with
  | .violation, _     => .refusee
  | _,          false => .refusee
  | .lacune,    true  => .enAttente
  | .admis,     true  => .admise

/-! ## 1. Les deux règles : lacunes de la table, refusées en amont -/

/-- **La compensation simple** (n° 172) : lacune de la table, refusée en amont — dans les deux sens. -/
theorem compensation_lacune_de_la_table_refusee_en_amont :
    statutPaire1112b ⟨Prim.D⁻, [Prim.P⁻], true⟩ = .lacune
  ∧ verdict ⟨Prim.D⁻, [Prim.P⁻], true⟩ = .refusee
  ∧ verdict ⟨Prim.P⁻, [Prim.D⁻], true⟩ = .refusee := by
  decide

/-- **Le reclassement de fonction** (n° 167) : lacune de la table, refusé en amont. -/
theorem reclassement_lacune_de_la_table_refuse_en_amont :
    statutPaire1112b ⟨Prim.e°, [Prim.e°], true⟩ = .lacune
  ∧ statutPaire1112b ⟨Prim.d°, [Prim.d°], true⟩ = .lacune
  ∧ verdict ⟨Prim.e°, [Prim.e°], true⟩ = .refusee
  ∧ verdict ⟨Prim.d°, [Prim.d°], true⟩ = .refusee := by
  decide

/-- **Le refus amont n'est pas une violation de R1** : la table ne condamne aucun de ces couples. -/
theorem le_refus_amont_n_est_pas_une_violation_de_R1 :
    [(Prim.D⁻, Prim.P⁻), (Prim.e°, Prim.e°), (Prim.d°, Prim.d°)].all
      (fun xy => statutPaire1112b ⟨xy.1, [xy.2], true⟩ != .violation
              && !bienFormeeAmont ⟨xy.1, [xy.2], true⟩) = true := by
  decide

/-! ## 2. Garde : la règle amont ne touche aucune paire admise -/

/-- **Garde.** Pour tous typages simples `a`, `x` : si la table admet `a ↔ x`, aucune règle amont ne la
    refuse. C'est l'énoncé des n° 167 et 172 : le refus porte sur la manière d'écrire, jamais sur une paire
    de la table. -/
theorem la_regle_amont_ne_touche_aucune_paire_admise :
    tousLesTypages.all (fun a => tousLesTypages.all (fun x =>
      !admisPaire1112b a [x] || bienFormeeAmont ⟨a, [x], true⟩)) = true := by
  decide

/-- **La garde tient après la n° 198** (CP-8 ; PR-29 §11) : la paire nouvelle `E− ↔ P−` n'est refusée par aucune règle amont. -/
theorem la_regle_amont_ne_touche_aucune_paire_admise_2312 :
    tousLesTypages.all (fun a => tousLesTypages.all (fun x =>
      !admisPaire2312 a [x] || bienFormeeAmont ⟨a, [x], true⟩)) = true := by
  decide

/-- **Et elle ne change aucune violation** : une écriture sans miroir ailleurs reste refusée par la table. -/
theorem une_violation_reste_une_violation :
    verdict ⟨Prim.P⁻, [], false⟩ = .refusee
  ∧ statutPaire1112b ⟨Prim.P⁻, [], false⟩ = .violation := by
  decide

/-! ## 3. Le témoin de lacune après la n° 172 -/

/-- **Témoin de lacune ouvert** : le composite retiré `D− ↔ C− + e` (D-i5, témoin `T06` de l'ontologie) est une
    lacune de la table et n'est refusé par aucune règle amont : il reste **en attente**. -/
theorem temoin_de_lacune_apres_172 :
    statutPaire1112b ⟨Prim.D⁻, [Prim.C⁻, Prim.e°], true⟩ = .lacune
  ∧ verdict ⟨Prim.D⁻, [Prim.C⁻, Prim.e°], true⟩ = .enAttente := by
  decide

/-- **Témoin discriminant** (R-7) : sur deux couples de même statut de table (lacune), la règle amont seule
    sépare « refusée » d'« en attente ». -/
theorem regle_amont_temoin_discriminant :
    statutPaire1112b ⟨Prim.D⁻, [Prim.P⁻], true⟩ = statutPaire1112b ⟨Prim.D⁻, [Prim.C⁻, Prim.e°], true⟩
  ∧ verdict ⟨Prim.D⁻, [Prim.P⁻], true⟩ ≠ verdict ⟨Prim.D⁻, [Prim.C⁻, Prim.e°], true⟩ := by
  decide

/-- **Une paire admise reste admise** : l'extinction simple `D− ↔ C−` (D-i5) passe la table et l'amont. -/
theorem l_extinction_simple_reste_admise :
    verdict ⟨Prim.D⁻, [Prim.C⁻], true⟩ = .admise := by
  decide

/-! ## 4. Lot 5 (n° 173) — une condition de branche : la consommation n'a pas de bénéficiaire

`ConsommationSansBeneficiaireShape` (décision 3 ; n° 73 : la condition vaut pour la paire, quel que soit le côté où figure
`e`). La paire `e ↔ P−` est dans la table ; l'écriture n'est bien formée que si l'effort ne va vers personne. Un effort
qui va vers quelqu'un est un transfert : il s'écrit autrement (obligation de restituer puis règlement — reprise d'un
budget par le fonds, épreuve LIFTS, `L3_reprise_don` refusée, `L3_reprise` + `L3_reprise_r` admises). Même patron que
la remise et la vente fusionnées (PR-29 §6, §8) : la paire est admise, l'écriture mal formée. -/

/-- Le destinataire déclaré d'un effort (extrait : sans bénéficiaire, ou un bénéficiaire). -/
inductive Destinataire where
  | sansBeneficiaire | beneficiaire
  deriving DecidableEq, Repr

/-- Bien formée : une consommation `e ↔ P−` n'a pas de bénéficiaire ; les autres écritures ne sont pas concernées. -/
def bienFormeeConsommation (e : EcritureObservee) (dest : Destinataire) : Bool :=
  !(((e.a == Prim.e° && e.b == [Prim.P⁻]) || (e.a == Prim.P⁻ && e.b == [Prim.e°])) && dest == .beneficiaire)

/-- **La consommation au profit de quelqu'un est refusée, la paire restant admise** (témoins `L3_reprise_don`,
    `H1_e_vers_P_moins` du test RATP). -/
theorem la_consommation_n_a_pas_de_beneficiaire :
    admisPaire1112b Prim.e° [Prim.P⁻] = true
  ∧ bienFormeeConsommation ⟨Prim.e°, [Prim.P⁻], true⟩ .beneficiaire = false
  ∧ bienFormeeConsommation ⟨Prim.P⁻, [Prim.e°], true⟩ .beneficiaire = false
  ∧ bienFormeeConsommation ⟨Prim.e°, [Prim.P⁻], true⟩ .sansBeneficiaire = true := by
  decide

/-- **Témoin discriminant** (R-7) : le destinataire change la bonne formation ; et la condition ne touche pas une autre
    paire (`e ↔ d`, effort qui produit un résultat). -/
theorem consommation_temoin_discriminant :
    bienFormeeConsommation ⟨Prim.e°, [Prim.P⁻], true⟩ .sansBeneficiaire
      ≠ bienFormeeConsommation ⟨Prim.e°, [Prim.P⁻], true⟩ .beneficiaire
  ∧ bienFormeeConsommation ⟨Prim.e°, [Prim.d°], true⟩ .beneficiaire = true := by
  decide

end ProfRegPR66
