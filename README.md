# ProfReg

Programme de preuve Lean 4 du **Modèle de Registres de Communalité (MRC), version 5.7**.

ProfReg formalise les conditions de bonne formation que le MRC déclare pour ses inscriptions. Il atteste des propriétés **formelles** ; il ne confère à aucune écriture un statut normatif, ne transforme aucune convention ni règle de second ordre en théorème, et ne décide d'aucune question collective. Le texte de référence est le set MRC v5.7 (`MRC_v5.7_NT-ARCH_Architecture_Couches0-3.md`, `MRC_v5.7_ProfReg_Consolide.md`).

## État de référence (29 décembre 2026, décisions du porteur n° 173 à n° 180, n° 183, n° 192, n° 198, n° 204 et n° 212 : PR-66 à PR-77, noms courts uniques, PR-29 §10 et §11)

| | |
| --- | --- |
| Théorèmes audités | **930** (883 d'architecture, 47 de texte) |
| `sorryAx` | **0** |
| Théorèmes dépendant de `Classical.choice` | **10** — exactement ceux dont un type est construit sur les réels |
| Déclarations `axiom` | **0** |
| Build | `lake build` sans erreur (build du porteur, 29 décembre 2026) |
| Journal | `audit/audit_2026-12-29_n212.log` (sha256 `d50cb5261bb61935ebc2cc4876413816ebd083f2a0932315fdc8408d69601632`) ; n° 212 : quarante-six théorèmes ajoutés (PR-76, date de révision d'une règle propre ; PR-77, dix règles, deux livres), quatre commentaires accordés au n° 210 (`d`, désir), aucun énoncé antérieur modifié ; journal précédent `audit/audit_2026-12-23_n204.log` (sha256 `c70b6d3ce92d93a3e8775e78b781ab1f7e2db21a1f2a17b44acedb7dae1fe528`) ; n° 204 : quinze théorèmes ajoutés (PR-75, comptabilité publique locale : crédits votés, engagement, deux registres, neutralisation, portée du hors domaine), docstrings de deux gardes (PR-29 §10 et §11) et d'un commentaire (PR-72) complétées, aucun énoncé antérieur modifié ; journal précédent `audit/audit_2026-12-23_n198.log` (sha256 `93ccfb3ff0446667bc605240e1c17ec848de1a8b7b26b1a3d54e4c79c4815e78`) ; n° 198 : dix théorèmes ajoutés (PR-29 §11, sortie hors du résultat et dette éteinte par un aléa ; PR-66, garde), aucun énoncé antérieur modifié ; journal précédent `audit/audit_2026-12-22_n192.log` (sha256 `aaf3db962428f98acec1a3bbc7e89c8cc6f73dec0e27556bd12d4c472d049b5c`) ; n° 192 : quatre théorèmes ajoutés (PR-29 §10, reprise d'un produit constaté d'avance), `bienFormeeDmoinsD` inchangée ; journal précédent `audit/audit_2026-12-21_n183.log` (sha256 `a64f5797df79be84fcb73e969819355d18766bf1d1b3bc14b44ee9cefe26d3f3`) ; n° 183 : quatre théorèmes renommés pour des noms courts uniques (`PR70_validation_temoin_discriminant`, `PR72_reprise_temoin_discriminant`, `PR74_statut_temoin_discriminant`, `PR74_une_ecriture_refusee_reste_refusee`), énoncés et preuves inchangés  |
| Identification | l'**arbre git** du commit publié (`git rev-parse HEAD^{tree}`), identique à celui de l'état local correspondant |

## Environnement épinglé

- Chaîne : `leanprover/lean4:v4.31.0-rc1` (`lean-toolchain`)
- Mathlib : révision `1a59aa5b8603fd850ee2dc6ef9e35a44fe351599` (`lakefile.lean`, `lake-manifest.json`)

## Rejouer

```bash
lake exe cache get
lake build
lake env lean Audit.lean > audit_rejoue.log
grep -c "^'" audit_rejoue.log          # attendu : 930
grep -c sorryAx audit_rejoue.log       # attendu : 0
grep -c Classical.choice audit_rejoue.log  # attendu : 10
lake env lean R7_Controle.lean         # silence attendu (contrôle de la table R-7)
```

**Critère de décompte.** Est compté tout `theorem` ou `lemma` atteignable depuis `ProfReg.lean` et audité par une ligne `#print axioms` dans `Audit.lean`. Un fichier non importé par `ProfReg.lean` n'est pas prouvé.

**Vocabulaire (9 décembre 2026).** « Teneur » est remplacé par « titulaire » (l'entité dont c'est le registre, partie à la relation), et par « écrivant » pour le registre de chaîne (PR-46, PR-47) — décisions du porteur V-a et E-6a à E-6c, fichier d'état du set n° 114 et suivante. Douze théorèmes, cinq définitions et le module PR-42 (`PR42_TitulairesIndependants`) changent de nom ; **les anciens noms restent valides en alias dépréciés** (`@[deprecated]`, des `def` hors décompte), et `ProfReg.PR42_TeneursIndependants` reste importable. Aucun énoncé ni aucune preuve n'est modifié.

## Organisation

- `ProfReg.lean` — racine : liste des modules compilés.
- `ProfReg/` — 79 modules (socle catégoriel, vérifications de grammaire, programme PR-1 à PR-65, sonde).
- `Audit.lean` — audit d'axiomes, une ligne par théorème.
- `R7_Controle.lean` — contrôle mécanique de la table des lectures de fonctions (règle R-7) ; ne contient que des `example`, hors décompte.

## Publication

Ce dépôt public ne porte que **l'état courant**, en un seul commit sans historique. Les versions antérieures sont conservées par le porteur, hors ligne. Publication : `outils/publier.sh` ; garde locale contre un push direct : `outils/pre-push`.

## Licence

Copyright (C) 2026 Pierre Musseau-Milesi.

Ce programme est un logiciel libre : vous pouvez le redistribuer et/ou le modifier selon les termes de la **GNU Affero General Public License, version 3** (`SPDX-License-Identifier: AGPL-3.0-only`), telle que publiée par la Free Software Foundation. Il est distribué dans l'espoir qu'il sera utile, mais **sans aucune garantie**. Texte complet : `LICENSE`.
