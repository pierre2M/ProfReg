import ProfReg.PR29_TableArites
/-!
# PR-62 — L'écriture duale à quatre couples

8 décembre 2026. Programme mrc-pced, étape 2 (note « Ontologie mrc-pced : l'application de CCO
à la grammaire P-C-E-D-e-d — bilan », §7) ; décisions n° 102 à 104 (fichier d'état, 12-08).
Lean 4 pur, sans Mathlib. Importe `ProfReg.PR29_TableArites`.

**Ce que le module formalise.** Une écriture duale entre deux livres A et B, écrite
`A (a₁ ; a₂) / B (b₁ ; b₂)`, se contrôle en **quatre couples** : un dans chaque livre
(`a₁ ↔ a₂`, `b₁ ↔ b₂`, lieu « un livre ») et deux miroirs (`a₁ ↔ b₁`, `a₂ ↔ b₂`, lieu
« deux livres »). Elle est bien formée si chaque couple appartient à la table non orientée
**avec le lieu qu'il exige**. Les quatre formes se lisent selon la décision n° 102 (`e` chez le
livre qui cède ou consomme, `d` chez celui qui obtient) et la lecture temporelle de `E` / `D`
(décision n° 103 : option 3-a).

**Pourquoi un module et non une section de PR-35.** PR-35 type ses lignes par `TypageIA`
(PR-20 : `C±`, `D±` seulement) ; les quatre couples exigent les six primitives de la sonde.
PR-35 dit si chaque ligne d'un registre a son miroir dans l'autre (existence) ; PR-62 dit si
les typages des quatre couples sont admis par la table (forme). Les deux contrôles se
composent sans se recouvrir `[CHOIX DE CONSTRUCTION DÉCLARÉ]`.

`[RÉSERVE DE MODÈLE]` Les branches « cas par cas » (`D+ ↔ D−`, `d ↔ e`) admettent tout lieu ;
la ligne composite `P+ + D+ ↔ P− + D−` n'est pas dans `branches` et n'est pas contrôlée ici ;
le lieu « trois livres » (B7) n'intervient pas dans une écriture à deux livres.
-/

namespace ProfRegPR62

open SondePCEDed ProfRegPR29

/-- Les lieux admis par une branche ; une branche « cas par cas » les admet tous. -/
def lieux (b : Branche) : List Lieu :=
  match b.lieu with
  | some l => [l]
  | none   => [.unLivre, .deuxLivres, .troisLivres]

/-- La paire `x ↔ y` figure dans la table, dans un sens ou dans l'autre, avec le lieu `l`. -/
def admisAvecLieu (t : List Branche) (x y : Typage) (l : Lieu) : Bool :=
  t.any (fun b => ((b.a == x && b.b == y) || (b.a == y && b.b == x)) && (lieux b).contains l)

/-- Une écriture duale `A (a₁ ; a₂) / B (b₁ ; b₂)` ; les miroirs sont `a₁ ↔ b₁` et `a₂ ↔ b₂`. -/
structure Duale4 where
  a₁ : Typage
  a₂ : Typage
  b₁ : Typage
  b₂ : Typage
  deriving DecidableEq, Repr

/-- Les quatre couples et le lieu que chacun exige. -/
def couples (w : Duale4) : List (Typage × Typage × Lieu) :=
  [ (w.a₁, w.a₂, .unLivre), (w.b₁, w.b₂, .unLivre)
  , (w.a₁, w.b₁, .deuxLivres), (w.a₂, w.b₂, .deuxLivres) ]

def bienFormee4 (t : List Branche) (w : Duale4) : Bool :=
  (couples w).all (fun c => admisAvecLieu t c.1 c.2.1 c.2.2)

/-- Les couples qui manquent — ce que l'instruction doit verser ou déclarer hors domaine
    (patron de l'état de rapprochement de PR-35, qui nomme l'écart). -/
def couplesManquants (t : List Branche) (w : Duale4) : List (Typage × Typage × Lieu) :=
  (couples w).filter (fun c => !admisAvecLieu t c.1 c.2.1 c.2.2)

/-! ## 1. La définition, dépliée — garde -/

/-- **Garde (R-5), jamais appui seul** : bien formée si et seulement si chacun des quatre
    couples appartient à la table non orientée avec son lieu. Énoncé de dépliage. -/
theorem bienFormee4_ssi (t : List Branche) (w : Duale4) :
    bienFormee4 t w = true ↔ ∀ c ∈ couples w, admisAvecLieu t c.1 c.2.1 c.2.2 = true := by
  simp [bienFormee4]

/-- **Garde (R-5)** : bien formée si et seulement si aucun couple ne manque. -/
theorem bienFormee4_ssi_aucun_manquant (t : List Branche) (w : Duale4) :
    bienFormee4 t w = true ↔ couplesManquants t w = [] := by
  simp only [bienFormee4, couplesManquants, couples, List.all_cons, List.all_nil, Bool.and_true,
    List.filter_cons, List.filter_nil]
  generalize admisAvecLieu t w.a₁ w.a₂ .unLivre = x₁
  generalize admisAvecLieu t w.b₁ w.b₂ .unLivre = x₂
  generalize admisAvecLieu t w.a₁ w.b₁ .deuxLivres = x₃
  generalize admisAvecLieu t w.a₂ w.b₂ .deuxLivres = x₄
  cases x₁ <;> cases x₂ <;> cases x₃ <;> cases x₄ <;> simp

/-- La lecture non orientée rend l'admission symétrique dans chaque paire. -/
theorem admisAvecLieu_symetrique (t : List Branche) (x y : Typage) (l : Lieu) :
    admisAvecLieu t x y l = admisAvecLieu t y x l := by
  simp [admisAvecLieu, Bool.or_comm]

/-- **Échanger A et B ne change pas le verdict** : l'écriture duale est symétrique, comme dans
    PR-35 (`ecriture_duale_symetrique`). -/
theorem bienFormee4_symetrique (t : List Branche) (w : Duale4) :
    bienFormee4 t ⟨w.b₁, w.b₂, w.a₁, w.a₂⟩ = bienFormee4 t w := by
  simp only [bienFormee4, couples, List.all_cons, List.all_nil, Bool.and_true]
  rw [admisAvecLieu_symetrique t w.b₁ w.a₁, admisAvecLieu_symetrique t w.b₂ w.a₂]
  cases admisAvecLieu t w.a₁ w.a₂ .unLivre <;> cases admisAvecLieu t w.b₁ w.b₂ .unLivre <;> rfl

/-! ## 2. Les formes d'échange de la version amendée (décisions n° 102 à 104)

A est l'acheteur ou le créancier, B le vendeur ou le débiteur. -/

/-- Troc : `A (e ; d) / B (d ; e)`. -/
def troc : Duale4 := ⟨Prim.e°, Prim.d°, Prim.d°, Prim.e°⟩
/-- Achat à crédit d'une prestation : `A (e ; E+) / B (d ; C+)` (3-a : la dette du client est
    un `E+` à sa naissance). -/
def achatACredit : Duale4 := ⟨Prim.e°, Prim.E⁺, Prim.d°, Prim.C⁺⟩
/-- Règlement par prestation : `A (e ; C−) / B (d ; D−)`. -/
def reglementParPrestation : Duale4 := ⟨Prim.e°, Prim.C⁻, Prim.d°, Prim.D⁻⟩
/-- Engagements réciproques dans un seul livre : `A (C+ ; D+) / B (D+ ; C+)`. -/
def engagementsReciproques : Duale4 := ⟨Prim.C⁺, Prim.D⁺, Prim.D⁺, Prim.C⁺⟩
/-- Miroirs `P ↔ E` : `A (P+ ; P−) / B (E+ ; E−)`. -/
def miroirsPE : Duale4 := ⟨Prim.P⁺, Prim.P⁻, Prim.E⁺, Prim.E⁻⟩

/-- **Le troc est admis, avant et après la décision n° 104.** -/
theorem le_troc_est_admis :
    bienFormee4 branches0412 troc = true ∧ bienFormee4 branches0812 troc = true := by
  decide

/-- **L'achat à crédit d'une prestation est admis depuis la décision n° 104** — témoin
    discriminant : sur la table du 04/12, il manque exactement `d ↔ C+` dans le livre de B. -/
theorem achat_a_credit_admis_depuis_n104 :
    bienFormee4 branches0812 achatACredit = true
  ∧ couplesManquants branches0412 achatACredit = [(Prim.d°, Prim.C⁺, .unLivre)] := by
  decide

/-- **Le règlement par prestation est admis depuis la décision n° 104** — sur la table du 04/12,
    manquent `e ↔ C−` chez A et `d ↔ D−` chez B. Côté B, la bonne formation exige en outre les
    deux déclarations de `bienFormeeDmoinsD` (PR-29 §6). -/
theorem reglement_par_prestation_admis_depuis_n104 :
    bienFormee4 branches0812 reglementParPrestation = true
  ∧ couplesManquants branches0412 reglementParPrestation =
      [(Prim.e°, Prim.C⁻, .unLivre), (Prim.d°, Prim.D⁻, .unLivre)] := by
  decide

/-- **Les engagements réciproques ne s'écrivent pas dans un seul livre** (décision n° 104, hors
    domaine) : les deux miroirs sont admis, les deux couples internes manquent. -/
theorem engagements_reciproques_refuses_dans_un_livre :
    couplesManquants branches0812 engagementsReciproques =
      [(Prim.C⁺, Prim.D⁺, .unLivre), (Prim.D⁺, Prim.C⁺, .unLivre)] := by
  decide

/-- **Un miroir `P ↔ E` est refusé** : les couples internes sont admis, les deux miroirs non. -/
theorem un_miroir_P_E_est_refuse :
    couplesManquants branches0812 miroirsPE =
      [(Prim.P⁺, Prim.E⁺, .deuxLivres), (Prim.P⁻, Prim.E⁻, .deuxLivres)] := by
  decide

/-! ## 3. Le lieu n'est pas inerte (contrôle d'ablation, patron de la décision n° 88) -/

/-- Le même contrôle, sans le lieu. -/
def bienFormee4SansLieu (t : List Branche) (w : Duale4) : Bool :=
  (couples w).all (fun c => t.any (fun b =>
    (b.a == c.1 && b.b == c.2.1) || (b.a == c.2.1 && b.b == c.1)))

/-- **Sans le lieu, les engagements réciproques passeraient** : c'est le lieu, déclaré par la
    colonne de la table (décision n° 101), qui les refuse. Une paire admise dans un livre n'est
    pas admise pour autant comme miroir, et réciproquement. -/
theorem sans_le_lieu_les_engagements_reciproques_passeraient :
    bienFormee4SansLieu branches0812 engagementsReciproques = true
  ∧ bienFormee4 branches0812 engagementsReciproques = false
  ∧ (admisAvecLieu branches0812 Prim.e° Prim.E⁺ .unLivre = true
     ∧ admisAvecLieu branches0812 Prim.e° Prim.E⁺ .deuxLivres = false)
  ∧ (admisAvecLieu branches0812 Prim.E⁺ Prim.C⁺ .deuxLivres = true
     ∧ admisAvecLieu branches0812 Prim.E⁺ Prim.C⁺ .unLivre = false) := by
  decide

end ProfRegPR62
