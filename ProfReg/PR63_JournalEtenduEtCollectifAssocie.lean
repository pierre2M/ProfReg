import ProfReg.PR36_RaccordAugmenteDuale
import ProfReg.PR37_RegistreDuMilieu
/-!
# PR-63 — Journal étendu d'une organisation ; collectif associé

9 décembre 2026. Programme mrc-pced, décisions du porteur D-4b, E-3a et P-b (fichier d'état du
set n° 119). Lean 4 pur, sans Mathlib. Importe `ProfReg.PR36_RaccordAugmenteDuale` et
`ProfReg.PR37_RegistreDuMilieu`, sans rien y modifier.

**Ce que le module formalise.**

1. **Le journal étendu d'une organisation** (D-4b : « le registre de communalité d'une
   organisation est son journal comptable étendu »). Une organisation qui **accepte** de créer
   son registre l'écrit elle-même (écrivant = titulaire) et déclare un régime **financier** et
   un référentiel **extra-financier** qui permettent d'en tirer ses états (E-3a (i) ; ontologie
   mrc-pced v0.4, `JournalEtenduShape`). Aucune **déclaration des concernés** n'est exigée :
   c'est le choix P-b — l'organisation relève de PR-36 (registre augmenté tenu), **non** de
   PR-37, dont `NatureTitulaire` reste `milieu | collectifHumain`.
2. **Le raccord à PR-36** : un journal étendu et le livre financier qu'on en tire, de même
   titulaire, forment un `RegistreAugmenteTenu` ; `raccord_augmente_duale` s'y applique.
3. **Le collectif associé** (E-3a (ii)–(iii), F-5) : l'organisation peut **refuser** ; un
   collectif de personnes attachées à elle peut alors tenir un registre **associé** à elle —
   registre de PR-37, de nature `collectifHumain`. Ses écritures sont validées par le collectif
   (son écrivant ou un concerné déclaré), **jamais par un organe de gouvernance de
   l'organisation** (refus) ; un autre validateur met l'écriture en attente (ontologie v0.4 :
   `CollectifAssocieShape`, `ValidationCollectifShape`). La position de l'organisation
   (accepte / refuse / non sollicitée) ne change pas l'issue.

**Ce que le module ne dit pas.** Il ne vérifie pas qu'une entité est une organisation, ni que
les organes déclarés sont les seuls : ce sont des **déclarations**. Il ne dit rien des
traductions elles-mêmes (NT-ARCH §8.4, §8.4ter) : un régime est ici un code et une famille.
-/

namespace ProfRegPR63

open ProfRegPR35
open ProfRegPR37 (NatureTitulaire DeclarationConcernes RegistreDuMilieu bienForme
  declarationValide ModeDeclaration)

/-! ## 1. Le journal étendu d'une organisation -/

/-- Famille d'un régime choisi (NT-ARCH §8.4 et §8.4ter). -/
inductive FamilleRegime where
  | financier
  | extraFinancier
  deriving DecidableEq, Repr

/-- Un régime choisi : un code (IFRS, PCG, ESRS…) et sa famille. -/
structure RegimeChoisi where
  code    : Nat
  famille : FamilleRegime
  deriving DecidableEq, Repr

/-- **Journal étendu** : le registre de communalité de l'organisation, son écrivant déclaré,
    les régimes qu'elle a choisis. -/
structure JournalEtendu (V : Type) where
  registre : Registre V
  ecrivant : Entite
  regimes  : List RegimeChoisi

/-- Au moins un régime de la famille `f` est choisi. -/
def aUneFamille (rs : List RegimeChoisi) (f : FamilleRegime) : Bool :=
  rs.any (fun r => r.famille == f)

/-- **Admissible** (E-3a (i)) : l'organisation écrit elle-même son journal et déclare un régime
    de chaque famille. -/
def admissible {V : Type} (J : JournalEtendu V) : Bool :=
  (J.ecrivant == J.registre.titulaire) && aUneFamille J.regimes .financier
    && aUneFamille J.regimes .extraFinancier

/-- **Garde (R-5)** : la lecture de `admissible`. -/
theorem journal_admissible_ssi {V : Type} (J : JournalEtendu V) :
    admissible J = true ↔
      (J.ecrivant = J.registre.titulaire ∧ aUneFamille J.regimes .financier = true
        ∧ aUneFamille J.regimes .extraFinancier = true) := by
  unfold admissible
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨ProfRegPR36.nat_eq_of_beq h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by rw [h1]; exact ProfRegPR36.nat_beq_refl _, h2⟩, h3⟩

/-- **Un écrivant tiers n'écrit pas le journal étendu** : l'organisation qui accepte écrit son
    registre elle-même. -/
theorem un_ecrivant_tiers_n_ecrit_pas_le_journal {V : Type} (J : JournalEtendu V)
    (h : J.ecrivant ≠ J.registre.titulaire) : admissible J = false := by
  cases hA : admissible J
  · rfl
  · exact absurd ((journal_admissible_ssi J).mp hA).1 h

/-- **Sans régime financier, pas de journal étendu.** -/
theorem sans_regime_financier_pas_de_journal {V : Type} (J : JournalEtendu V)
    (h : aUneFamille J.regimes .financier = false) : admissible J = false := by
  unfold admissible
  rw [h, Bool.and_false, Bool.false_and]

/-- **Sans référentiel extra-financier, pas de journal étendu.** -/
theorem sans_referentiel_extra_financier_pas_de_journal {V : Type} (J : JournalEtendu V)
    (h : aUneFamille J.regimes .extraFinancier = false) : admissible J = false := by
  unfold admissible
  rw [h, Bool.and_false]

/-! ## 2. Raccord à PR-36 -/

/-- Le journal étendu et le livre financier qu'on en tire (même titulaire) forment un registre
    augmenté tenu au sens de PR-36. -/
def versAugmente {Vf V : Type} (J : JournalEtendu V) (fin : Registre Vf)
    (h : fin.titulaire = J.registre.titulaire) : ProfRegPR36.RegistreAugmenteTenu Vf V :=
  ⟨fin, J.registre, h⟩

/-- **Raccord** : si le livre financier tiré du journal étendu est cohérent avec lui (N3) et si
    le journal est en écriture duale avec le registre de B (N2), toute ligne financière envers B
    a son miroir, de rôle opposé, dans le registre de B. C'est `raccord_augmente_duale` (PR-36)
    lu sur le journal étendu. -/
theorem raccord_journal_etendu {Vf V : Type} (J : JournalEtendu V) (fin : Registre Vf)
    (h : fin.titulaire = J.registre.titulaire) (RB : Registre V)
    (hA : ProfRegPR36.Coherent (versAugmente J fin h)) (hD : EcritureDuale J.registre RB)
    (l : Ligne Vf) (hl : l ∈ fin.lignes) (hlB : l.contrepartie = RB.titulaire) :
    ∃ c ∈ J.registre.lignes, c.contrepartie = RB.titulaire ∧
      ∃ m ∈ RB.lignes, m.contrepartie = J.registre.titulaire
        ∧ ProfRegPR20.roleDeTypage m.typage ≠ ProfRegPR20.roleDeTypage c.typage :=
  ProfRegPR36.raccord_augmente_duale (versAugmente J fin h) RB hA hD l hl hlB

/-! ## 3. Témoins du journal étendu -/

def organisation : Entite := 50
def fournisseur  : Entite := 51
def ifrs : RegimeChoisi := ⟨1, .financier⟩
def esrs : RegimeChoisi := ⟨2, .extraFinancier⟩

def journalOrganisation (rs : List RegimeChoisi) : JournalEtendu Nat :=
  ⟨⟨organisation, [⟨fournisseur, .Dplus, 100⟩]⟩, organisation, rs⟩

/-- La même organisation, lue — à tort — dans PR-37 : une déclaration sans concernés ni règle
    d'inclusion. -/
def declarationOrganisation : DeclarationConcernes :=
  ⟨organisation, .collectifHumain, none, [], organisation, none, .arretee, some 2030⟩

/-- **Témoin de P-b** : l'organisation qui écrit son journal et déclare ses deux régimes est
    admissible sans aucun concerné ; lue dans PR-37, la même entité serait refusée. -/
theorem une_organisation_ecrit_son_journal_sans_concernes :
    admissible (journalOrganisation [ifrs, esrs]) = true
    ∧ declarationValide declarationOrganisation 2026 = false := by
  decide

/-- **Témoin discriminant** : le référentiel extra-financier change le verdict. -/
theorem le_referentiel_extra_financier_temoin_discriminant :
    admissible (journalOrganisation [ifrs]) = false
    ∧ admissible (journalOrganisation [ifrs, esrs]) = true := by
  decide

/-! ## 4. Le collectif associé (E-3a (ii)–(iii), F-5) -/

/-- Position déclarée de l'organisation. -/
inductive StatutOrganisation where
  | accepte
  | refuse
  | nonSollicitee
  deriving DecidableEq, Repr

/-- **Registre associé** : un registre de PR-37 tenu par un collectif de personnes attachées à
    l'organisation, avec les organes de gouvernance déclarés de celle-ci. -/
structure RegistreAssocie (V : Type) where
  registre     : RegistreDuMilieu V
  organisation : Entite
  statut       : StatutOrganisation
  organes      : List Entite

/-- Issue de la validation d'une écriture du registre associé. -/
inductive IssueValidation where
  | admise
  | enAttente
  | refusee
  deriving DecidableEq, Repr

/-- **Validation par `v`** : refusée si le titulaire n'est pas un collectif humain ou si `v` est
    un organe de l'organisation ; admise si `v` est l'écrivant ou un concerné déclaré ; en
    attente sinon. -/
def issueValidation {V : Type} (C : RegistreAssocie V) (v : Entite) : IssueValidation :=
  if !(C.registre.declaration.nature == .collectifHumain) || C.organes.contains v then .refusee
  else if (v == C.registre.declaration.ecrivant) || C.registre.declaration.concernes.contains v
    then .admise
  else .enAttente

/-- **La validation par un organe de l'organisation est refusée**, quel que soit le validateur
    (même un concerné). -/
theorem validation_par_un_organe_refusee {V : Type} (C : RegistreAssocie V) (v : Entite)
    (h : C.organes.contains v = true) : issueValidation C v = .refusee := by
  unfold issueValidation
  rw [h, Bool.or_true]
  rfl

/-- **Seul un collectif humain tient un registre associé** : un registre de milieu ne peut pas
    l'être. -/
theorem seul_un_collectif_humain_tient_un_registre_associe {V : Type} (C : RegistreAssocie V)
    (v : Entite) (h : C.registre.declaration.nature = .milieu) :
    issueValidation C v = .refusee := by
  unfold issueValidation
  rw [h]
  rfl

/-- **La position de l'organisation ne change pas l'issue** : son refus n'empêche pas le
    collectif (E-3a (ii)–(iii)). -/
theorem le_statut_de_l_organisation_ne_change_pas_l_issue {V : Type} (C : RegistreAssocie V)
    (s : StatutOrganisation) (v : Entite) :
    issueValidation { C with statut := s } v = issueValidation C v := rfl

/-- Opposabilité du registre associé : celle de PR-37, pour un collectif humain. -/
def opposableAssocie {V : Type} (t : Nat) (C : RegistreAssocie V) : Bool :=
  bienForme C.registre t && (C.registre.declaration.nature == .collectifHumain)

/-- **Conservativité sur PR-37** : l'association n'ajoute aucune voie d'opposabilité. -/
theorem l_association_ne_change_pas_PR37 {V : Type} (t : Nat) (C : RegistreAssocie V)
    (h : opposableAssocie t C = true) : bienForme C.registre t = true := by
  unfold opposableAssocie at h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-! ## 5. Témoins du collectif associé -/

def collectif : Entite := 60
def conseil   : Entite := 61
def membreA   : Entite := 62
def membreB   : Entite := 63
def tiers     : Entite := 64
def delegue   : Entite := 65

/-- Le collectif écrit lui-même son registre ; l'interprète est le délégué. `cs` : concernés. -/
def declAssocie (cs : List Entite) : DeclarationConcernes :=
  ⟨collectif, .collectifHumain, some 3, cs, collectif, some delegue, .arretee, some 2030⟩

def associe (cs : List Entite) (s : StatutOrganisation) : RegistreAssocie Nat :=
  ⟨⟨declAssocie cs, ⟨collectif, []⟩, rfl, none⟩, organisation, s, [conseil]⟩

/-- **Témoin discriminant** : un concerné valide (admise), le conseil de l'organisation non
    (refusée), un tiers met en attente — l'organisation ayant refusé. -/
theorem validation_temoin_discriminant :
    issueValidation (associe [membreA, membreB] .refuse) membreA = .admise
    ∧ issueValidation (associe [membreA, membreB] .refuse) conseil = .refusee
    ∧ issueValidation (associe [membreA, membreB] .refuse) tiers = .enAttente := by
  decide

/-- Issue sans la garde des organes (ablation). -/
def issueSansGarde {V : Type} (C : RegistreAssocie V) (v : Entite) : IssueValidation :=
  if !(C.registre.declaration.nature == .collectifHumain) then .refusee
  else if (v == C.registre.declaration.ecrivant) || C.registre.declaration.concernes.contains v
    then .admise
  else .enAttente

/-- **Ablation** : sans la garde des organes, un membre du conseil qui est aussi concerné
    validerait les écritures du collectif. La garde n'est pas inerte. -/
theorem sans_la_garde_des_organes_le_conseil_validerait :
    issueSansGarde (associe [membreA, conseil] .accepte) conseil = .admise
    ∧ issueValidation (associe [membreA, conseil] .accepte) conseil = .refusee := by
  decide

end ProfRegPR63
