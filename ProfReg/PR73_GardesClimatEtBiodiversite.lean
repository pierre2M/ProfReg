import ProfReg.PR66_ReglesAmontDeLaTable
/-!
# PR-73 — Gardes du climat (n° 177) et de la biodiversité (n° 179)

Décision n° 179 (14/12/2026), instruite avec l'instruction n° 178 (`Instruction_Biodiversite_E4_2026-12-13.md`,
§ PR-73). Ensemble Ontologie (`Ontologie_PCEDed/`, v0.13) : `mrc-pced-shapes.ttl` §29 (`ScopeGESShape`,
`LigneGESShape`, `CibleClimatShape`) et §30 (`CompensationShape`, `ZeroPerteNetteShape`,
`EvitementNonContrefactuelShape`, `SitePresDeZoneShape`, `ZoneSansTypeShape`) ; témoins n° 177 (G, PG, PC) et
n° 179 (B1 à B7, PB1 à PB5, sites et zones) ; épreuves RATP climat (n° 177) et E4 (n° 179).

**Ce que le fichier établit.**
· **Climat (D-1 (c), D-3, D-4).** Un point d'émissions bien formé n'agrège que des émissions brutes : aucune
  absorption, aucun crédit (théorème général). Son montant **ne dépend pas du budget** : ajouter au registre les
  écritures d'allocation et de clôture ne change pas la somme (théorème général, pour toute liste) — c'est
  l'invariance constatée par l'épreuve RATP climat, ici démontrée. Une cible nette n'est bien formée que liée à sa
  cible brute, et jamais en ESRS (E1 AR 12).
· **Biodiversité (D-B2, D-B3 (a), D-B4).** La compensation qui éteint une dette est refusée, la paire restant
  admise par la table ; la compensation sans milieu compensé déclaré est refusée ; un point qui agrège une
  compensation avec un impact (« zéro perte nette ») est refusé ; l'évitement non marqué contrefactuel est admis et
  marqué ; un site « près de » sans zone d'influence et une zone sans type sont mis en attente.
· **Garde.** Les règles E4 ne touchent aucune écriture qui n'est pas une compensation : son verdict est celui de
  PR-66. Elles ne rendent jamais admise une écriture que PR-66 refuse.

**Ce qu'il n'établit pas.** Les montants (sommes en `Nat`, unités entières) ne sont pas les décimaux de
l'ontologie ; le rattachement d'un point à son registre et à son référentiel est celui de PR-64, non redoublé.
Le partage d'une cible combinée par scope (L-177-1) et le typage des absorptions (L-177-2, provisoire
`P+ ↔ E+`) restent ouverts : rien ici ne les tranche. Le verdict réutilise `ProfRegPR66.Verdict`.
-/

namespace ProfRegPR73

open SondePCEDed ProfRegPR29 ProfRegPR66

/-! ## 1. Climat — lignes d'inventaire et points d'émissions (n° 177) -/

/-- Nature d'une ligne du registre climat : émission brute (`e ↔ D+`), absorption, crédit carbone, ou écriture
    du budget (allocation `P+ ↔ E+`, subvention, clôture) — D-1 (c). -/
inductive NatureGES where
  | emission | absorption | credit | budget
  deriving DecidableEq, Repr

structure LigneGES where
  nature : NatureGES
  quantite : Nat
  deriving DecidableEq, Repr

def estEmission : NatureGES → Bool
  | .emission => true
  | _ => false

def estBudget : NatureGES → Bool
  | .budget => true
  | _ => false

/-- Un point d'émissions (E1-8, S2 §29 a)) est bien formé s'il n'agrège que des émissions (`LigneGESShape`,
    `ScopeGESShape` : ni absorption, ni crédit). -/
def pointEmissionsBienForme (ls : List LigneGES) : Bool := ls.all (fun l => estEmission l.nature)

/-- Ce que le point agrège dans un registre : ses émissions. -/
def emissions (ls : List LigneGES) : List LigneGES := ls.filter (fun l => estEmission l.nature)

def somme : List LigneGES → Nat
  | [] => 0
  | l :: r => l.quantite + somme r

/-- **Un point bien formé n'agrège aucune absorption ni aucun crédit** (pas de net). -/
theorem point_bien_forme_sans_absorption_ni_credit (ls : List LigneGES) (h : pointEmissionsBienForme ls = true) :
    ∀ l ∈ ls, l.nature ≠ .absorption ∧ l.nature ≠ .credit := by
  intro l hl
  have h1 : estEmission l.nature = true := List.all_eq_true.mp h l hl
  constructor <;> intro h2 <;> rw [h2] at h1 <;> exact Bool.noConfusion h1

/-- La liste des émissions d'un registre forme toujours un point bien formé. -/
theorem les_emissions_forment_un_point_bien_forme (ls : List LigneGES) :
    pointEmissionsBienForme (emissions ls) = true :=
  List.all_eq_true.mpr (fun _ hx => (List.mem_filter.mp hx).2)

theorem emissions_append (a b : List LigneGES) : emissions (a ++ b) = emissions a ++ emissions b :=
  List.filter_append a b

theorem somme_append (a b : List LigneGES) : somme (a ++ b) = somme a + somme b := by
  induction a with
  | nil => simp [somme]
  | cons l r ih => simp [somme, ih, Nat.add_assoc]

theorem emissions_du_budget (bs : List LigneGES) (hb : bs.all (fun l => estBudget l.nature) = true) :
    emissions bs = [] := by
  induction bs with
  | nil => rfl
  | cons l r ih =>
    have hl : estBudget l.nature = true := List.all_eq_true.mp hb l List.mem_cons_self
    have hr : r.all (fun l => estBudget l.nature) = true :=
      List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp hb x (List.mem_cons_of_mem l hx))
    have he : estEmission l.nature = false := by
      cases hc : l.nature <;> rw [hc] at hl <;> first | rfl | exact Bool.noConfusion hl
    have := ih hr
    unfold emissions at *
    simp only [List.filter, he, this]

/-- **Invariance par le budget (D-1 (c)).** Ajouter au registre des écritures de budget (allocation, subvention,
    clôture) ne change pas le montant du point d'émissions — pour tout registre et tout budget. -/
theorem le_point_ne_depend_pas_du_budget (ls bs : List LigneGES) (hb : bs.all (fun l => estBudget l.nature) = true) :
    somme (emissions (ls ++ bs)) = somme (emissions ls) := by
  rw [emissions_append, somme_append, emissions_du_budget bs hb]; rfl

/-- **Le « net » écrit comme point est refusé** (témoin PG de l'épreuve RATP climat : une émission et une absorption
    de 1 000 t). -/
theorem le_net_ecrit_comme_point_est_refuse :
    pointEmissionsBienForme [⟨.emission, 1000⟩, ⟨.absorption, 1000⟩] = false
  ∧ somme (emissions [⟨.emission, 1000⟩, ⟨.absorption, 1000⟩]) = 1000 := by
  decide

/-- Une cible climat (D-4) : nette ou brute, liée ou non à sa cible brute, publiée ou non en ESRS. -/
structure Cible where
  nette : Bool
  bruteAssociee : Bool
  esrs : Bool
  deriving DecidableEq, Repr

/-- `CibleClimatShape` : une cible nette n'est bien formée que liée à sa brute, et jamais en ESRS (E1 AR 12). -/
def cibleBienFormee (c : Cible) : Bool := !c.nette || (c.bruteAssociee && !c.esrs)

/-- **Cibles — témoin discriminant** (R-7) : la brute passe toujours ; la nette ne passe que liée et hors ESRS. -/
theorem cibles_temoin_discriminant :
    cibleBienFormee ⟨false, false, true⟩ = true
  ∧ cibleBienFormee ⟨true, true, false⟩ = true
  ∧ cibleBienFormee ⟨true, false, false⟩ = false
  ∧ cibleBienFormee ⟨true, true, true⟩ = false := by
  decide

/-! ## 2. Biodiversité — la compensation (n° 179, D-B3 (a), D-B4) -/

/-- L'étape de la hiérarchie d'atténuation déclarée sur l'écriture (E4 AR 7 d)), si elle l'est. -/
inductive Etape where
  | eviter | reduire | restaurer | compenser
  deriving DecidableEq, Repr

/-- Ce que l'ontologie lit d'une écriture E4 en plus de ses typages. -/
structure AttributsE4 where
  etape : Option Etape
  /-- `mrc:capitalVise` : pour une compensation, le registre du milieu compensé. -/
  capitalVise : Bool
  contrefactuel : Bool
  deriving DecidableEq, Repr

/-- L'écriture porte-t-elle un côté `D−` ? -/
def porteDmoins (e : EcritureObservee) : Bool := e.a == Prim.D⁻ || e.b.contains Prim.D⁻

/-- `CompensationShape` : la compensation n'éteint pas la dette envers le milieu atteint, et déclare son milieu
    compensé. -/
def compensationBienFormee (e : EcritureObservee) (x : AttributsE4) : Bool :=
  x.etape != some .compenser || (!porteDmoins e && x.capitalVise)

/-- Le verdict E4 : la règle de compensation s'ajoute au verdict de PR-66 (table, puis règles amont). -/
def verdictE4 (e : EcritureObservee) (x : AttributsE4) : Verdict :=
  if compensationBienFormee e x then verdict e else .refusee

/-- Marque (Warning) : un évitement qui n'est pas déclaré contrefactuel (`EvitementNonContrefactuelShape`). -/
def evitementNonMarque (x : AttributsE4) : Bool := x.etape == some .eviter && !x.contrefactuel

/-- **La compensation qui éteint la dette est refusée, la paire restant admise** (témoin `B4`, `D− ↔ e`). Même
    patron que PR-66 §4 : la paire est dans la table, l'écriture est mal formée. -/
theorem la_compensation_n_eteint_pas_la_dette :
    verdict ⟨Prim.D⁻, [Prim.e°], true⟩ = .admise
  ∧ verdictE4 ⟨Prim.D⁻, [Prim.e°], true⟩ ⟨some .compenser, true, false⟩ = .refusee := by
  decide

/-- **La compensation s'inscrit au profit du milieu compensé** (témoins `B3` admis, `B5` refusé) : `P+ ↔ d`, capital
    visé déclaré ; sans lui, refusée. -/
theorem la_compensation_declare_son_milieu :
    verdictE4 ⟨Prim.P⁺, [Prim.d°], true⟩ ⟨some .compenser, true, false⟩ = .admise
  ∧ verdictE4 ⟨Prim.P⁺, [Prim.d°], true⟩ ⟨some .compenser, false, false⟩ = .refusee := by
  decide

/-- **Témoin discriminant** (R-7) : même étape, même capital visé ; le côté `D−` seul sépare admise de refusée. -/
theorem compensation_temoin_discriminant :
    verdict ⟨Prim.P⁺, [Prim.d°], true⟩ = verdict ⟨Prim.D⁻, [Prim.e°], true⟩
  ∧ verdictE4 ⟨Prim.P⁺, [Prim.d°], true⟩ ⟨some .compenser, true, false⟩
      ≠ verdictE4 ⟨Prim.D⁻, [Prim.e°], true⟩ ⟨some .compenser, true, false⟩ := by
  decide

/-- **Garde.** Une écriture qui n'est pas une compensation garde le verdict de PR-66, quels que soient ses
    autres attributs E4 (restaurer, réduire, éviter : ce sont des règlements ou des effets, non des règles). -/
theorem les_regles_E4_ne_touchent_que_la_compensation (e : EcritureObservee) (x : AttributsE4)
    (h : x.etape ≠ some .compenser) : verdictE4 e x = verdict e := by
  have : compensationBienFormee e x = true := by
    unfold compensationBienFormee
    cases he : x.etape with
    | none => rfl
    | some s => cases s <;> simp_all
  simp [verdictE4, this]

/-- **Et elles ne rendent rien admissible** : une écriture refusée par PR-66 reste refusée. -/
theorem une_ecriture_refusee_reste_refusee (e : EcritureObservee) (x : AttributsE4)
    (h : verdict e = .refusee) : verdictE4 e x = .refusee := by
  unfold verdictE4; split <;> simp_all

/-- **L'évitement non marqué est admis et marqué** (témoins `B6`, `B7` ; L-7, n° 172) : la marque ne change pas
    le verdict. -/
theorem l_evitement_non_marque_est_signale :
    verdictE4 ⟨Prim.e°, [Prim.d°], true⟩ ⟨some .eviter, false, false⟩ = .admise
  ∧ evitementNonMarque ⟨some .eviter, false, false⟩ = true
  ∧ evitementNonMarque ⟨some .eviter, false, true⟩ = false := by
  decide

/-! ## 3. Biodiversité — points, sites et zones (D-B2, D-B3 (a)) -/

/-- Une ligne agrégée par un point E4 : compensation ou non. -/
def zeroPerteNette (ls : List Bool) : Bool := ls.any id && ls.any (fun c => !c)

/-- `ZeroPerteNetteShape` : un point qui agrège une compensation **et** une autre ligne est refusé ; un point qui
    n'agrège que des compensations (E4-3 §15, effets des compensations) ou que des impacts est admis. -/
def pointE4BienForme (ls : List Bool) : Bool := !zeroPerteNette ls

/-- **Zéro perte nette — témoin discriminant** (R-7) : témoins `PB1` (impact seul), `PB2` (compensation seule),
    `PB3` (les deux, refusé). -/
theorem zero_perte_nette_temoin_discriminant :
    pointE4BienForme [false] = true ∧ pointE4BienForme [true] = true ∧ pointE4BienForme [false, true] = false := by
  decide

/-- Un site (D-B2) : près d'une zone sensible ou non, zone d'influence déclarée ou non. -/
structure Site where
  presDeZone : Bool
  zoneInfluence : Bool
  deriving DecidableEq, Repr

/-- `SitePresDeZoneShape` et `ZoneSansTypeShape` : MISE EN ATTENTE, jamais refus. -/
def verdictSite (s : Site) : Verdict := if s.presDeZone && !s.zoneInfluence then .enAttente else .admise
def verdictZone (nomme type_ : Bool) : Verdict := if nomme && type_ then .admise else .enAttente

/-- **Sites et zones** (témoins `siteB`, `siteC`, `zoneSansType` ; épreuve E4 : Biganos et la Leyre) : jamais
    refusés ; « près de » sans zone d'influence et zone sans type sont en attente. -/
theorem sites_et_zones_en_attente_jamais_refuses (s : Site) (n t : Bool) :
    verdictSite s ≠ .refusee ∧ verdictZone n t ≠ .refusee := by
  unfold verdictSite verdictZone; constructor <;> split <;> decide

theorem sites_et_zones_temoin_discriminant :
    verdictSite ⟨true, true⟩ = .admise ∧ verdictSite ⟨true, false⟩ = .enAttente ∧ verdictSite ⟨false, false⟩ = .admise
  ∧ verdictZone true true = .admise ∧ verdictZone true false = .enAttente := by
  decide

end ProfRegPR73
