/-!
# PR-64 — Points de donnée : la traduction agrégative dans un référentiel de durabilité

9 décembre 2026. Programme mrc-pced, décision du porteur du 09/12/2026, 21 h 27 (fichier d'état du
set n° 132) : donner à l'agrégation un appui dans ProfReg, porter la règle C-17 du pilote C au noyau
et y refuser (divergence X21 de la table de fidélité). Lean 4 pur, sans Mathlib, sans import.

**Ce que le module formalise.** Un référentiel de durabilité (ESRS, VS, VSME, IFRS S1-S2 ; NT-ARCH
§8.4ter) ne se traduit pas ligne à ligne : sa traduction est un **point de donnée** qui agrège des
lignes d'un registre (décisions F-3, F-4 ; NT-ARCH §8.4, mode agrégatif). Un point est **bien formé**
pour un registre si et seulement si :

1. il relève d'un référentiel que le titulaire du registre a choisi (décision E-2) ;
2. un point de **déclaration** (politique, cible, gouvernance) n'agrège aucune ligne (F-4) ;
3. il n'agrège que des lignes **de ce registre** — aucune agrégation entre registres (CONV-14 ;
   F-2 α : un périmètre consolidé est un titulaire distinct) ;
4. il n'agrège aucune ligne qui est le **total repris** d'une règle de calcul publiée (F-1 ; v0.4.1 :
   le total serait compté avec ses feuilles) ;
5. son **périmètre**, s'il est déclaré, est celui du registre (F-2) ;
6. chaque ligne agrégée porte une **mesure dans le valorimètre** du point (F-7).

S'y ajoute le **statut de traduction** d'une ligne dans un référentiel (E-2a) : TRADUITE si et
seulement si un point de ce référentiel l'agrège — un statut TRADUITE sans point qui agrège la ligne,
ou SANS_TRADUCTION alors qu'un point l'agrège, est contredit.

L'**adossement** (un point de flux ou de solde agrège au moins une ligne) n'est **pas** une
condition de bonne formation : un point non adossé est mal formé et marqué (E4), non refusé — le
témoin `l_adossement_n_est_pas_une_condition_de_bonne_formation` le fixe.

**Ce que le module ne dit pas.** Il ne recalcule pas la valeur publiée d'un point ; il ne vérifie
pas qu'un code est un référentiel de durabilité, ni qu'une ligne marquée « total repris » l'est
vraiment (déclaration de la source ESEF, F-1) ; il ne dit rien de la traduction financière ligne à
ligne (NT-ARCH §8.4, mouvement M). Les identités (lignes, référentiels, périmètres, unités) sont des
codes : la règle des deux portes de PR-31 s'applique à leur encodage.
-/

namespace ProfRegPR64

/-! ## 1. Lignes, registres, points -/

/-- Une ligne vue par l'agrégation : son identifiant, la marque « total repris » de sa source, les
    unités de ses mesures (F-7). -/
structure LigneP where
  id          : Nat
  totalRepris : Bool
  unites      : List Nat
  deriving DecidableEq, Repr

/-- Un registre vu par l'agrégation : titulaire, périmètre déclaré, référentiels de durabilité
    choisis, lignes. -/
structure RegistreP where
  titulaire    : Nat
  perimetre    : Option Nat
  referentiels : List Nat
  lignes       : List LigneP
  deriving DecidableEq, Repr

/-- Sorte d'un point de donnée (F-4). -/
inductive Sorte where
  | flux
  | solde
  | declaration
  deriving DecidableEq, Repr

/-- Un point de donnée : identifiant, référentiel, sorte, périmètre et valorimètre déclarés,
    identifiants des lignes agrégées. -/
structure Point where
  id          : Nat
  referentiel : Nat
  sorte       : Sorte
  perimetre   : Option Nat
  valorimetre : Option Nat
  lignes      : List Nat
  deriving DecidableEq, Repr

/-- La ligne `i` est inscrite dans le registre. -/
def estLigne (R : RegistreP) (i : Nat) : Bool := R.lignes.any (fun l => l.id == i)

/-- La ligne `i` du registre est un total repris. -/
def estTotalRepris (R : RegistreP) (i : Nat) : Bool := R.lignes.any (fun l => l.id == i && l.totalRepris)

/-- Toute ligne `i` du registre porte une mesure d'unité `v`. -/
def porteMesure (R : RegistreP) (v i : Nat) : Bool := R.lignes.all (fun l => l.id != i || l.unites.contains v)

/-! ## 2. Bonne formation d'un point (C-17, refus) -/

def referentielChoisi (R : RegistreP) (p : Point) : Bool := R.referentiels.contains p.referentiel

def declarationVide (p : Point) : Bool :=
  match p.sorte with
  | .declaration => p.lignes.isEmpty
  | _ => true

def dansLeRegistre (R : RegistreP) (p : Point) : Bool := p.lignes.all (estLigne R)

def sansTotalRepris (R : RegistreP) (p : Point) : Bool := p.lignes.all (fun i => !estTotalRepris R i)

def perimetreCoherent (R : RegistreP) (p : Point) : Bool :=
  match p.perimetre, R.perimetre with
  | some x, some y => x == y
  | _, _ => true

def mesuresDansValorimetre (R : RegistreP) (p : Point) : Bool :=
  match p.valorimetre with
  | none => true
  | some v => p.lignes.all (porteMesure R v)

/-- **Bien formé** : les six conditions. -/
def bienForme (R : RegistreP) (p : Point) : Bool :=
  referentielChoisi R p && declarationVide p && dansLeRegistre R p && sansTotalRepris R p
    && perimetreCoherent R p && mesuresDansValorimetre R p

/-- **Adossé** (§7.2) : un point de flux ou de solde agrège au moins une ligne. Hors bonne formation. -/
def adosse (p : Point) : Bool :=
  match p.sorte with
  | .declaration => true
  | _ => !p.lignes.isEmpty

/-- **Garde (R-5)** : la lecture de `bienForme`. -/
theorem point_bien_forme_ssi (R : RegistreP) (p : Point) :
    bienForme R p = true ↔
      (referentielChoisi R p = true ∧ declarationVide p = true ∧ dansLeRegistre R p = true
        ∧ sansTotalRepris R p = true ∧ perimetreCoherent R p = true ∧ mesuresDansValorimetre R p = true) := by
  unfold bienForme
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

/-- **Un point d'un référentiel que le titulaire n'a pas choisi est refusé** (E-2). -/
theorem referentiel_non_choisi_refuse (R : RegistreP) (p : Point)
    (h : referentielChoisi R p = false) : bienForme R p = false := by
  unfold bienForme
  rw [h]
  rfl

/-- **Un point de déclaration qui agrège une ligne est refusé** (F-4). -/
theorem declaration_qui_agrege_refusee (R : RegistreP) (p : Point)
    (hs : p.sorte = .declaration) (hl : p.lignes ≠ []) : bienForme R p = false := by
  have h : declarationVide p = false := by
    unfold declarationVide
    rw [hs]
    cases hp : p.lignes with
    | nil => exact absurd hp hl
    | cons _ _ => rfl
  unfold bienForme
  rw [h, Bool.and_false]
  rfl

/-- Lecture d'un `all` faux : un membre le met en défaut. -/
theorem all_faux_de_membre {l : List Nat} {f : Nat → Bool} {i : Nat} (hi : i ∈ l) (hf : f i = false) :
    l.all f = false := by
  cases h : l.all f
  · rfl
  · have := List.all_eq_true.mp h i hi
    rw [hf] at this
    exact absurd this Bool.false_ne_true

/-- **Aucune agrégation hors du registre** (CONV-14 ; F-2 α) : un point qui agrège une ligne que le
    registre ne porte pas est refusé. -/
theorem aucune_agregation_hors_du_registre (R : RegistreP) (p : Point) (i : Nat)
    (hi : i ∈ p.lignes) (hR : estLigne R i = false) : bienForme R p = false := by
  have h : dansLeRegistre R p = false := all_faux_de_membre hi hR
  unfold bienForme
  rw [h, Bool.and_false, Bool.false_and, Bool.false_and, Bool.false_and]

/-- **Un total repris n'est pas agrégé** (F-1 ; v0.4.1) : le total serait compté avec ses feuilles. -/
theorem un_total_repris_n_est_pas_agrege (R : RegistreP) (p : Point) (i : Nat)
    (hi : i ∈ p.lignes) (ht : estTotalRepris R i = true) : bienForme R p = false := by
  have hf : (fun i => !estTotalRepris R i) i = false := by
    show (!estTotalRepris R i) = false
    rw [ht]
    rfl
  have h : sansTotalRepris R p = false := all_faux_de_membre hi hf
  unfold bienForme
  rw [h, Bool.and_false, Bool.false_and, Bool.false_and]

/-- **Un périmètre contredit est refusé** (F-2). -/
theorem perimetre_contredit_refuse (R : RegistreP) (p : Point) (x y : Nat)
    (hp : p.perimetre = some x) (hR : R.perimetre = some y) (hxy : (x == y) = false) :
    bienForme R p = false := by
  have h : perimetreCoherent R p = false := by
    unfold perimetreCoherent
    rw [hp, hR]
    exact hxy
  unfold bienForme
  rw [h, Bool.and_false, Bool.false_and]

/-- **Une ligne agrégée sans mesure dans le valorimètre du point est refusée** (F-7). -/
theorem mesure_absente_refusee (R : RegistreP) (p : Point) (v i : Nat)
    (hv : p.valorimetre = some v) (hi : i ∈ p.lignes) (hm : porteMesure R v i = false) :
    bienForme R p = false := by
  have h : mesuresDansValorimetre R p = false := by
    unfold mesuresDansValorimetre
    rw [hv]
    exact all_faux_de_membre hi hm
  unfold bienForme
  rw [h, Bool.and_false]

/-! ## 3. Statut de traduction d'une ligne dans un référentiel (E-2a) -/

/-- Statut déclaré : TRADUITE (avec le point qui traduit, s'il est nommé) ou SANS_TRADUCTION. -/
inductive Statut where
  | traduite (point : Option Nat)
  | sansTraduction
  deriving DecidableEq, Repr

/-- Un point du référentiel `c` agrège la ligne `i`. -/
def agregeePar (pts : List Point) (c i : Nat) : Bool := pts.any (fun p => p.referentiel == c && p.lignes.contains i)

/-- Le point `q`, du référentiel `c`, agrège la ligne `i`. -/
def pointe (pts : List Point) (q c i : Nat) : Bool :=
  pts.any (fun p => p.id == q && (p.referentiel == c && p.lignes.contains i))

/-- **Statut cohérent** : TRADUITE nomme un point de ce référentiel qui agrège la ligne ;
    SANS_TRADUCTION, aucun point de ce référentiel ne l'agrège. -/
def statutCoherent (pts : List Point) (c i : Nat) : Statut → Bool
  | .traduite (some q) => pointe pts q c i
  | .traduite none => false
  | .sansTraduction => !agregeePar pts c i

/-- **TRADUITE sans point est contredit.** -/
theorem traduite_sans_point_contredite (pts : List Point) (c i : Nat) :
    statutCoherent pts c i (.traduite none) = false := rfl

/-- **SANS_TRADUCTION alors qu'un point agrège la ligne est contredit.** -/
theorem sans_traduction_mais_agregee_contredite (pts : List Point) (c i : Nat)
    (h : agregeePar pts c i = true) : statutCoherent pts c i .sansTraduction = false := by
  show (!agregeePar pts c i) = false
  rw [h]
  rfl

/-- **Un point qui traduit la ligne l'agrège** : la traduction dans un référentiel de durabilité est
    l'agrégation (F-3). -/
theorem pointe_implique_agregee (pts : List Point) (q c i : Nat)
    (h : pointe pts q c i = true) : agregeePar pts c i = true := by
  unfold pointe at h
  unfold agregeePar
  obtain ⟨p, hp, hq⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨p, hp, (Bool.and_eq_true _ _).mp hq |>.2⟩

/-! ## 4. Témoins et ablation -/

/-- Registre témoin : trois lignes en MWh (unité 3), dont la troisième est, selon `tot`, un total
    repris ; périmètre 7 ; référentiel choisi 2. -/
def registreTemoin (tot : Bool) : RegistreP :=
  ⟨1, some 7, [2], [⟨10, false, [3]⟩, ⟨11, false, [3]⟩, ⟨12, tot, [3]⟩]⟩

def pointTemoin (ls : List Nat) : Point := ⟨100, 2, .flux, some 7, some 3, ls⟩

/-- **Témoin** : le point qui agrège les trois lignes feuilles, dans son valorimètre et son
    périmètre, est bien formé. -/
theorem point_temoin_bien_forme : bienForme (registreTemoin false) (pointTemoin [10, 11, 12]) = true := by
  decide

/-- **Témoin discriminant du total repris** : la même agrégation est refusée dès que la troisième ligne
    est un total repris ; sans elle, le point est bien formé (le total reste inscrit, marqué). -/
theorem total_repris_temoin_discriminant :
    bienForme (registreTemoin true) (pointTemoin [10, 11, 12]) = false
      ∧ bienForme (registreTemoin true) (pointTemoin [10, 11]) = true := by
  decide

/-- Bonne formation **sans la garde du total repris** (ablation). -/
def bienFormeSansGardeTotal (R : RegistreP) (p : Point) : Bool :=
  referentielChoisi R p && declarationVide p && dansLeRegistre R p
    && perimetreCoherent R p && mesuresDansValorimetre R p

/-- **Ablation** : sans la garde du total repris, le point qui compte le total avec ses feuilles
    passerait. La garde n'est pas inerte. -/
theorem sans_la_garde_du_total_le_double_compte_passerait :
    bienFormeSansGardeTotal (registreTemoin true) (pointTemoin [10, 11, 12]) = true
      ∧ bienForme (registreTemoin true) (pointTemoin [10, 11, 12]) = false := by
  decide

/-- **Témoin de classement** : un point de flux qui n'agrège aucune ligne est bien formé mais non
    adossé — l'adossement est une marque (E4), non une condition de refus. -/
theorem l_adossement_n_est_pas_une_condition_de_bonne_formation :
    bienForme (registreTemoin false) (pointTemoin []) = true ∧ adosse (pointTemoin []) = false := by
  decide

/-- **Témoin discriminant du statut** : TRADUITE par le point 100 est cohérent si le point agrège la
    ligne, contredit sinon. -/
theorem statut_de_traduction_temoin_discriminant :
    statutCoherent [pointTemoin [10]] 2 10 (.traduite (some 100)) = true
      ∧ statutCoherent [pointTemoin []] 2 10 (.traduite (some 100)) = false := by
  decide

end ProfRegPR64
