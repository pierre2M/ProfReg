import ProfReg.PR63_JournalEtenduEtCollectifAssocie
import ProfReg.PR70_GardesDeRegimeValidationReprise
/-!
# PR-71 — Raccord de la garde de régime (PR-70) aux registres de PR-37 et au journal étendu de PR-63

Décision n° 174 (13/12/2026), suite de la n° 173. PR-70 modélise la garde de régime sur un type local
(`NatureRegistre` : organisation, milieu, collectif ; `RegistreR` : nature et régimes choisis). Ce fichier le relie
aux structures déjà démontrées :
· un **registre de PR-37** (`RegistreDuMilieu`) — milieu ou collectif humain — se lit comme un `RegistreR` de même
  nature **sans régime** : PR-37 ne porte aucun régime choisi, et le raccord le rend explicite ;
· un **journal étendu de PR-63** (`JournalEtendu`) se lit comme un `RegistreR` d'organisation dont les régimes sont
  les codes de ses régimes choisis ;
· un **registre associé** (PR-63 §4) est un registre de PR-37 : même garde.

**Ce que le fichier établit.**
· La correspondance des natures est injective et n'atteint jamais « organisation » : un registre de PR-37 n'est pas
  un journal d'organisation.
· Un registre de PR-37 est bien formé au sens de PR-70 et n'admet aucune traduction hors ancrage (registre associé
  compris).
· La garde du journal étendu suit exactement ses régimes choisis ; un journal **admissible** (PR-63) admet au moins
  une traduction financière et une traduction extra-financière — l'admissibilité de PR-63 et la garde de PR-70 sont
  compatibles, sans redondance ni conflit.

**Ce qu'il n'établit pas.** La comptabilité tenue (`ComptabiliteTenue` de l'ontologie) n'a pas de structure propre
dans ce fichier : elle est modélisée dans **PR-72** (décision n° 175), qui la lit par la même garde.
`[CHANGEMENT DE BASE TRACÉ — n° 175 : la version n° 174 de cet en-tête la déclarait non modélisée dans ProfReg]`

`[CHANGEMENT DE BASE TRACÉ — l'en-tête de PR-70 annonçait le raccord impossible faute de Mathlib : erreur de
l'instructeur, PR-37 et PR-63 n'importent pas Mathlib ; corrigé par ce fichier]`
-/

namespace ProfRegPR71

open ProfRegPR70

/-- La nature PR-37 d'un titulaire, lue par la garde de PR-70. -/
def natureDe : ProfRegPR37.NatureTitulaire → NatureRegistre
  | .milieu          => .milieu
  | .collectifHumain => .collectif

/-- Un registre de PR-37 vu par la garde : sa nature, et aucun régime (PR-37 n'en porte pas). -/
def vueMilieu {V : Type} (R : ProfRegPR37.RegistreDuMilieu V) : RegistreR :=
  ⟨natureDe R.declaration.nature, []⟩

/-- Un journal étendu de PR-63 vu par la garde : une organisation, et les codes de ses régimes choisis. -/
def vueJournal {V : Type} (J : ProfRegPR63.JournalEtendu V) : RegistreR :=
  ⟨.organisation, J.regimes.map (·.code)⟩

/-! ## 1. Les natures -/

/-- **La correspondance des natures est injective.** -/
theorem natureDe_injective (a b : ProfRegPR37.NatureTitulaire) (h : natureDe a = natureDe b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- **Un registre de PR-37 n'est jamais lu comme une organisation.** -/
theorem natureDe_jamais_organisation (n : ProfRegPR37.NatureTitulaire) : natureDe n ≠ .organisation := by
  cases n <;> intro h <;> cases h

/-! ## 2. Registres de PR-37 et registres associés -/

/-- **Un registre de PR-37 est bien formé au sens de PR-70** (aucun régime déclaré). -/
theorem vue_milieu_bien_formee {V : Type} (R : ProfRegPR37.RegistreDuMilieu V) :
    registreBienForme (vueMilieu R) = true := by
  simp [registreBienForme, vueMilieu]

/-- **Un registre de PR-37 n'admet aucune traduction hors ancrage**, quel que soit le régime ; l'ancrage passe. -/
theorem un_registre_de_PR37_n_admet_que_l_ancrage {V : Type} (R : ProfRegPR37.RegistreDuMilieu V) (r : Nat) :
    traductionAdmise (vueMilieu R) r false = false ∧ traductionAdmise (vueMilieu R) r true = true := by
  simp [traductionAdmise, vueMilieu]

/-- **Le registre associé de PR-63 suit la même garde** : c'est un registre de PR-37. -/
theorem le_registre_associe_n_admet_que_l_ancrage {V : Type} (C : ProfRegPR63.RegistreAssocie V) (r : Nat) :
    traductionAdmise (vueMilieu C.registre) r false = false :=
  (un_registre_de_PR37_n_admet_que_l_ancrage C.registre r).1

/-! ## 3. Journal étendu de PR-63 -/

/-- **La garde du journal étendu suit exactement ses régimes choisis** (garde R-5 : dépliage, jamais appui seul). -/
theorem la_garde_suit_les_regimes_du_journal {V : Type} (J : ProfRegPR63.JournalEtendu V) (r : Nat) :
    traductionAdmise (vueJournal J) r false = (J.regimes.map (·.code)).contains r := by
  simp [traductionAdmise, vueJournal]

/-- Un régime de la famille `f` est choisi : il existe dans la liste. -/
theorem existe_regime_de_famille (rs : List ProfRegPR63.RegimeChoisi) (f : ProfRegPR63.FamilleRegime)
    (h : ProfRegPR63.aUneFamille rs f = true) : ∃ r ∈ rs, r.famille = f := by
  unfold ProfRegPR63.aUneFamille at h
  obtain ⟨r, hr, hf⟩ := List.any_eq_true.mp h
  exact ⟨r, hr, by simpa using hf⟩

/-- **Un journal admissible traduit dans une famille financière et dans une famille extra-financière** : l'admissibilité
    de PR-63 et la garde de PR-70 sont compatibles. -/
theorem un_journal_admissible_traduit_dans_les_deux_familles {V : Type} (J : ProfRegPR63.JournalEtendu V)
    (h : ProfRegPR63.admissible J = true) :
    ∃ rf re : ProfRegPR63.RegimeChoisi, rf.famille = .financier ∧ re.famille = .extraFinancier
      ∧ traductionAdmise (vueJournal J) rf.code false = true
      ∧ traductionAdmise (vueJournal J) re.code false = true := by
  obtain ⟨_, hf, he⟩ := (ProfRegPR63.journal_admissible_ssi J).mp h
  obtain ⟨rf, hrf, hff⟩ := existe_regime_de_famille J.regimes .financier hf
  obtain ⟨re, hre, hfe⟩ := existe_regime_de_famille J.regimes .extraFinancier he
  refine ⟨rf, re, hff, hfe, ?_, ?_⟩
  · simp only [la_garde_suit_les_regimes_du_journal, List.contains_iff_mem, List.mem_map]
    exact ⟨rf, hrf, rfl⟩
  · simp only [la_garde_suit_les_regimes_du_journal, List.contains_iff_mem, List.mem_map]
    exact ⟨re, hre, rfl⟩

/-! ## 4. Témoin -/

/-- Un journal d'organisation qui a choisi le PCG (1, financier) et CARE (2, extra-financier). -/
def journalTemoin : ProfRegPR63.JournalEtendu Nat :=
  ⟨⟨1, []⟩, 1, [⟨1, .financier⟩, ⟨2, .extraFinancier⟩]⟩

/-- **Témoin discriminant** (R-7) : la même traduction en CARE (2) est admise dans le journal qui l'a choisie, refusée
    dans un journal qui ne l'a pas choisie ; et le témoin est admissible au sens de PR-63. -/
theorem raccord_temoin_discriminant :
    ProfRegPR63.admissible journalTemoin = true
  ∧ traductionAdmise (vueJournal journalTemoin) 2 false = true
  ∧ traductionAdmise (vueJournal { journalTemoin with regimes := [⟨1, .financier⟩] }) 2 false = false := by
  decide

end ProfRegPR71
