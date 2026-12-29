import ProfReg.PR66_ReglesAmontDeLaTable
import ProfReg.PR71_RaccordGardeDeRegime
/-!
# PR-72 — La comptabilité tenue

Décision n° 175 (13/12/2026). Ensemble Ontologie (`Ontologie_PCEDed/`, v0.4.2 et suivantes) : la classe
`mrc:ComptabiliteTenue` (« livres d'une entité dont un régime comptable admis est déclaré », §8.4 ; décision E-1),
la forme `ComptabiliteTenueRegimeShape` (deux MISES EN ATTENTE) et la troisième contrainte de `JournalEtenduShape`
(reprise d'une comptabilité tenue d'un autre titulaire : REFUSÉE). Jusqu'ici la comptabilité tenue n'avait pas de
structure propre dans ProfReg (PR-71, « Ce qu'il n'établit pas »).

**Ce que le fichier établit.**
· **Régime déclaré** (§8.5.0, `ComptabiliteTenueRegimeShape` (a)) : une comptabilité tenue sans régime comptable
  déclaré est **mise en attente, jamais refusée**. Un régime comptable est un régime de famille financière : dans
  l'ontologie, les régimes comptables admis (IFRS, PCG, M57, GESTION, CARE ; `PCP` retiré, décision n° 194) sont tous de famille financière, et les
  référentiels de durabilité tous de famille extra-financière (`mrc-pced.ttl`, l. 557-561 et 637-647).
· **Une comptabilité tenue n'est pas un journal étendu** (décision E-1) : un seul régime financier suffit à la
  comptabilité tenue, alors que PR-63 refuse le journal étendu qui n'a pas aussi un référentiel extra-financier.
· **Traduction** : hors ancrage, le verdict suit exactement la garde de régime de PR-70 (refus si le régime n'est
  pas choisi) ; la traduction d'ancrage n'est **jamais refusée**, mais dans un régime non choisi elle est **mise en
  attente** (`ComptabiliteTenueRegimeShape` (b), décision X1). PR-70 admet l'ancrage sans condition : les deux niveaux
  se composent — PR-70 dit ce qui n'est pas refusé, ce fichier dit ce qui reste en attente.
· **Reprise** (décision E-1) : un journal étendu ne reprend que la comptabilité tenue de son propre titulaire ; la
  reprise admise est un registre augmenté tenu au sens de PR-36, et `raccord_journal_etendu` (PR-63) s'y applique.

**Contrepartie existante, non redoublée.** Le hors domaine de la décision n° 104 (`C+ ↔ D+` et `C− ↔ D−` dans un
seul livre d'une comptabilité tenue, `HorsDomaineShape`) est déjà démontré dans PR-29
(`engagements_reciproques_hors_domaine_dans_un_livre`).

**Ce qu'il n'établit pas.** L'équivalence d'identifiants de l'ontologie (`mrc:identifiantEquivalent`, clôture
transitive) n'est pas modélisée : `Entite` est lu comme l'identifiant canonique de la classe d'équivalence
`[INFÉRENCE DÉCLARÉE — la canonicalisation est faite en amont ; sans elle, une reprise entre deux identifiants
équivalents serait refusée ici et admise par l'ontologie]`. Le statut d'admission d'un régime (ADMIS, CANDIDAT NON
INSTANCIABLE) n'est pas modélisé : un régime est un code et une famille, comme dans PR-63. Le verdict réutilise
`ProfRegPR66.Verdict` (`statut_r1` de `valider.py`).
-/

namespace ProfRegPR72

open ProfRegPR63 ProfRegPR70
open ProfRegPR66 (Verdict)

/-! ## 1. La comptabilité tenue et son régime déclaré -/

/-- **Comptabilité tenue** : les livres d'une entité (un registre de PR-35, avec son titulaire) et les régimes
    comptables qu'elle déclare. Type distinct du journal étendu : la disjonction de l'ontologie
    (`ComptabiliteTenue` ⊥ `RegistreDeCommunalite`) est donnée par construction. -/
structure ComptabiliteTenue (V : Type) where
  registre : ProfRegPR35.Registre V
  regimes  : List RegimeChoisi

/-- Un régime comptable est déclaré : au moins un régime de famille financière. -/
def regimeComptableDeclare {V : Type} (C : ComptabiliteTenue V) : Bool := aUneFamille C.regimes .financier

/-- Verdict sur la comptabilité tenue elle-même (`ComptabiliteTenueRegimeShape` (a), Warning). -/
def verdictDeclaration {V : Type} (C : ComptabiliteTenue V) : Verdict :=
  if regimeComptableDeclare C then .admise else .enAttente

/-- **Sans régime comptable déclaré, la comptabilité tenue est mise en attente.** -/
theorem sans_regime_comptable_en_attente {V : Type} (C : ComptabiliteTenue V)
    (h : regimeComptableDeclare C = false) : verdictDeclaration C = .enAttente := by
  simp [verdictDeclaration, h]

/-- **Le défaut de régime n'est jamais un refus** (Warning, non Violation). -/
theorem le_defaut_de_regime_n_est_jamais_un_refus {V : Type} (C : ComptabiliteTenue V) :
    verdictDeclaration C ≠ .refusee := by
  cases h : regimeComptableDeclare C <;> simp [verdictDeclaration, h]

/-- Une comptabilité tenue de l'organisation de PR-63, avec les régimes `rs`. -/
def livreOrganisation (rs : List RegimeChoisi) : ComptabiliteTenue Nat :=
  ⟨(journalOrganisation []).registre, rs⟩

/-- **Une comptabilité tenue n'est pas un journal étendu** (E-1) : la même organisation, avec le seul IFRS, tient une
    comptabilité admise ; son journal étendu, avec le même régime, est refusé par PR-63. -/
theorem une_comptabilite_tenue_n_est_pas_un_journal_etendu :
    verdictDeclaration (livreOrganisation [ifrs]) = .admise
  ∧ admissible (journalOrganisation [ifrs]) = false := by
  decide

/-! ## 2. Traduction : garde de PR-70 et ancrage en attente -/

/-- La comptabilité tenue vue par la garde de PR-70 : une organisation et les codes de ses régimes. -/
def vueComptabilite {V : Type} (C : ComptabiliteTenue V) : RegistreR :=
  ⟨.organisation, C.regimes.map (·.code)⟩

/-- Verdict sur une traduction dans le régime `r` d'un côté inscrit dans la comptabilité tenue : admise si le régime
    est déclaré ; sinon refusée (`GardeRegimeShape`), sauf la traduction d'ancrage, mise en attente
    (`ComptabiliteTenueRegimeShape` (b)). -/
def verdictTraduction {V : Type} (C : ComptabiliteTenue V) (r : Nat) (ancrage : Bool) : Verdict :=
  if (C.regimes.map (·.code)).contains r then .admise else if ancrage then .enAttente else .refusee

/-- **Garde (R-5)** : hors ancrage, la garde de PR-70 sur la comptabilité tenue est l'appartenance aux régimes
    déclarés. -/
theorem la_garde_suit_les_regimes_declares {V : Type} (C : ComptabiliteTenue V) (r : Nat) :
    traductionAdmise (vueComptabilite C) r false = (C.regimes.map (·.code)).contains r := by
  simp [traductionAdmise, vueComptabilite]

/-- **Raccord à PR-70** : hors ancrage, la traduction est refusée si et seulement si la garde de PR-70 la refuse. -/
theorem hors_ancrage_refus_ssi_garde_de_PR70 {V : Type} (C : ComptabiliteTenue V) (r : Nat) :
    verdictTraduction C r false = .refusee ↔ traductionAdmise (vueComptabilite C) r false = false := by
  rw [la_garde_suit_les_regimes_declares]
  unfold verdictTraduction
  cases (C.regimes.map (·.code)).contains r <;> decide

/-- **La traduction d'ancrage n'est jamais refusée.** -/
theorem l_ancrage_n_est_jamais_refuse {V : Type} (C : ComptabiliteTenue V) (r : Nat) :
    verdictTraduction C r true ≠ .refusee := by
  unfold verdictTraduction
  cases (C.regimes.map (·.code)).contains r <;> decide

/-- **Délimitation** : dans un régime non déclaré, PR-70 admet l'ancrage, et l'ancrage reste en attente. Les deux
    niveaux ne se contredisent pas : PR-70 ne refuse pas, l'ontologie suspend. -/
theorem ancrage_hors_regime_admis_par_PR70_en_attente_ici {V : Type} (C : ComptabiliteTenue V) (r : Nat)
    (h : (C.regimes.map (·.code)).contains r = false) :
    traductionAdmise (vueComptabilite C) r true = true ∧ verdictTraduction C r true = .enAttente := by
  refine ⟨by simp [traductionAdmise], ?_⟩
  unfold verdictTraduction
  rw [h]
  decide

/-- **Témoin discriminant** (R-7) : le régime déclaré change le verdict sur la comptabilité tenue ; sur l'ancrage, la
    déclaration du régime change « en attente » en « admise » ; hors ancrage, le régime non déclaré donne un refus. -/
theorem declaration_temoin_discriminant :
    verdictDeclaration (livreOrganisation [ifrs]) = .admise
  ∧ verdictDeclaration (livreOrganisation [esrs]) = .enAttente
  ∧ verdictTraduction (livreOrganisation [ifrs]) 1 true = .admise
  ∧ verdictTraduction (livreOrganisation [ifrs]) 3 true = .enAttente
  ∧ verdictTraduction (livreOrganisation [ifrs]) 3 false = .refusee := by
  decide

/-! ## 3. Reprise dans un journal étendu (décision E-1) -/

/-- **Reprise admise** : le journal étendu et la comptabilité tenue ont le même titulaire. -/
def repriseAdmise {V W : Type} (J : JournalEtendu V) (C : ComptabiliteTenue W) : Bool :=
  C.registre.titulaire == J.registre.titulaire

/-- Lemme : une reprise admise donne l'égalité des titulaires. -/
theorem titulaire_de_reprise {V W : Type} {J : JournalEtendu V} {C : ComptabiliteTenue W}
    (h : repriseAdmise J C = true) : C.registre.titulaire = J.registre.titulaire :=
  ProfRegPR36.nat_eq_of_beq h

/-- **La reprise de la comptabilité tenue d'un autre titulaire est refusée.** -/
theorem reprise_d_un_autre_titulaire_refusee {V W : Type} (J : JournalEtendu V) (C : ComptabiliteTenue W)
    (h : C.registre.titulaire ≠ J.registre.titulaire) : repriseAdmise J C = false := by
  cases hr : repriseAdmise J C
  · rfl
  · exact absurd (titulaire_de_reprise hr) h

/-- **Raccord de la reprise** : la comptabilité tenue reprise est le livre financier du registre augmenté tenu de
    PR-36 ; si elle est cohérente avec le journal étendu et si celui-ci est en écriture duale avec le registre de B,
    toute ligne de la comptabilité tenue envers B a son miroir, de rôle opposé, dans le registre de B. C'est
    `raccord_journal_etendu` (PR-63) lu sur la reprise. -/
theorem raccord_de_la_reprise {V W : Type} (J : JournalEtendu V) (C : ComptabiliteTenue W)
    (hr : repriseAdmise J C = true) (RB : ProfRegPR35.Registre V)
    (hA : ProfRegPR36.Coherent (versAugmente J C.registre (titulaire_de_reprise hr)))
    (hD : ProfRegPR35.EcritureDuale J.registre RB)
    (l : ProfRegPR35.Ligne W) (hl : l ∈ C.registre.lignes) (hlB : l.contrepartie = RB.titulaire) :
    ∃ c ∈ J.registre.lignes, c.contrepartie = RB.titulaire ∧
      ∃ m ∈ RB.lignes, m.contrepartie = J.registre.titulaire
        ∧ ProfRegPR20.roleDeTypage m.typage ≠ ProfRegPR20.roleDeTypage c.typage :=
  raccord_journal_etendu J C.registre (titulaire_de_reprise hr) RB hA hD l hl hlB

/-- **Témoin discriminant** (R-7) : le titulaire change l'issue de la reprise. -/
theorem PR72_reprise_temoin_discriminant :
    repriseAdmise (journalOrganisation [ifrs, esrs]) (livreOrganisation [ifrs]) = true
  ∧ repriseAdmise (journalOrganisation [ifrs, esrs])
      (⟨⟨fournisseur, []⟩, [ifrs]⟩ : ComptabiliteTenue Nat) = false := by
  decide

end ProfRegPR72
