module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achim Ilchmann, Jonas Kirchhoff, Manuel
   Schaller, "Port-Hamiltonian descriptor systems are relative generically controllable and
   stabilizable", arXiv:2302.05156, https://arxiv.org/abs/2302.05156v1, DOI:
   https://doi.org/10.1007/s00498-024-00392-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05156.BlockMatrixGenericity
public import Papers.arxiv_2302_05156.DAEControllability

/-!
# Relative Genericity of Port-Hamiltonian Descriptor Controllability

Theorem 4.1 (`thm:main_corollary`) and Corollary 4.2 (`Cor:contr-DAE-pH`) of `arXiv:2302.05156v1`
(Ilchmann, Kirchhoff, and Schaller, *Port-Hamiltonian descriptor systems are relative generically
controllable and stabilizable*): dimension criteria for relative generic controllability (and its
complement) across the five controllability notions in `sigmaH`, `sigmaSDH`, and `sigmaDH`,
unconstrained Wonham-genericity equivalences, repaired Corollary 4.2 equivalences, and standard
Lean-axiom disproofs of the swapped literal Corollary 4.2 statement.

## Main declarations

* `Papers.arxiv_2302_05156.controllabilityDimCond`: sharp `(ℓ, n, m)` condition for each
  `ControllabilityConcept`.
* `Papers.arxiv_2302_05156.isRelGenericVS_controllableSetH_iff`,
  `isRelGenericVS_controllableSetSDH_iff`, `isRelGenericVS_controllableSetDH_iff` and `*_compl_iff`:
  Theorem 4.1 (`thm:main_corollary`) for conservative, semi-dissipative, and dissipative systems.
* `Papers.arxiv_2302_05156.isGenericVS_controllableSet_iff`,
  `cor42_controllability_equiv_H`, `cor42_controllability_equiv_SDH`,
  `cor42_controllability_equiv_DH`: unconstrained criteria and repaired Corollary 4.2 equivalences.
* `Papers.arxiv_2302_05156.not_isGenericVS_controllableSetH`,
  `not_isGenericVS_controllableSetSDH`, `not_isGenericVS_controllableSetDH`,
  `exists_counterexample_cor42_literal`: ambient non-genericity and Corollary 4.2 literal disproof.

## Source correspondence

* Section 4 (`thm:main_corollary`, `Cor:contr-DAE-pH`)

## Formalization Notes

* In Corollary 4.2 (`Cor:contr-DAE-pH`, lines 1781–1783 of `arXiv:2302.05156v1`), the prose swaps
  "generically" and "relative generically in `Σ_{ℓ,n,m}^H`" between port-Hamiltonian systems (which
  lie in the proper algebraic subset `{J = -J^*, E^* Q = Q^* E}` whenever `ℓ > 0` and are never
  Wonham-generic in ambient parameter space) and unconstrained systems `Σ_{ℓ,n,m}`. The repaired
  equivalences `cor42_controllability_equiv_*` match the proof citations (`[IlchKirc21]` Theorem 2.3
  and Theorem 4.1), while `not_isGenericVS_controllableSet*` and
  `exists_counterexample_cor42_literal` refute the literal statement under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_05156

open Matrix Set

/-! ### Dimension Conditions for Controllability (`thm:main_corollary`) -/

/-- Sharp dimension condition on `(ℓ, n, m)` for (relative) generic controllability of type `c`. -/
def controllabilityDimCond (c : ControllabilityConcept) (ℓ n m : ℕ) : Prop :=
  match c with
  | .freelyInitializable => ℓ ≤ n + m
  | .impulse => ℓ ≤ n + m
  | .behavioural => ℓ ≠ n + m
  | .complete => ℓ < n + m
  | .strong => ℓ < n + m

theorem controllabilityDimCond_def (c : ControllabilityConcept) (ℓ n m : ℕ) :
    controllabilityDimCond c ℓ n m = match c with
      | .freelyInitializable => ℓ ≤ n + m
      | .impulse => ℓ ≤ n + m
      | .behavioural => ℓ ≠ n + m
      | .complete => ℓ < n + m
      | .strong => ℓ < n + m := by
  rfl

@[simp]
lemma controllabilityDimCond_freelyInitializable (ℓ n m : ℕ) :
    controllabilityDimCond .freelyInitializable ℓ n m ↔ ℓ ≤ n + m := by rfl

@[simp]
lemma controllabilityDimCond_impulse (ℓ n m : ℕ) :
    controllabilityDimCond .impulse ℓ n m ↔ ℓ ≤ n + m := by rfl

@[simp]
lemma controllabilityDimCond_behavioural (ℓ n m : ℕ) :
    controllabilityDimCond .behavioural ℓ n m ↔ ℓ ≠ n + m := by rfl

@[simp]
lemma controllabilityDimCond_complete (ℓ n m : ℕ) :
    controllabilityDimCond .complete ℓ n m ↔ ℓ < n + m := by rfl

@[simp]
lemma controllabilityDimCond_strong (ℓ n m : ℕ) :
    controllabilityDimCond .strong ℓ n m ↔ ℓ < n + m := by rfl

/-! ### Shared Generic-Dichotomy and Ambient Non-Genericity Helpers -/

private lemma not_isRelGenericVS_of_compl_main {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S V : Set E} (hV : V.Nonempty) (hc : IsRelGenericVS Sᶜ V) : ¬ IsRelGenericVS S V :=
  fun hS ↦ by
    have hinter := (hS.inter hc).nonempty_inter hV
    simp at hinter

private lemma isGenericVS_iff_isGenericVS_compl_helper {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Nonempty E] {S : Set E} {P : Prop}
    (hpos : P → IsGenericVS S) (hneg : ¬ P → IsGenericVS Sᶜ) :
    (IsGenericVS S ↔ P) ∧ (IsGenericVS Sᶜ ↔ ¬ P) := by
  have huniv : (Set.univ : Set E).Nonempty := Set.univ_nonempty
  refine ⟨⟨fun hS ↦ by
    by_contra hnP
    have hs1 := isRelGenericVS_univ_iff_isGenericVS.mpr hS
    have hs2 := isRelGenericVS_univ_iff_isGenericVS.mpr (hneg hnP)
    exact not_isRelGenericVS_of_compl_main huniv hs2 hs1, hpos⟩,
    ⟨fun hSc hP ↦ not_isRelGenericVS_of_compl_main huniv
      (isRelGenericVS_univ_iff_isGenericVS.mpr hSc)
      (isRelGenericVS_univ_iff_isGenericVS.mpr (hpos hP)), hneg⟩⟩

private lemma isRelGenericVS_controllableSetH_aux (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (c : ControllabilityConcept) :
    (controllabilityDimCond c ℓ n m →
      IsRelGenericVS (controllableSetH 𝕜 ℓ n m c) (sigmaH 𝕜 ℓ n m)) ∧
    (¬ controllabilityDimCond c ℓ n m →
      IsRelGenericVS (controllableSetH 𝕜 ℓ n m c)ᶜ (sigmaH 𝕜 ℓ n m)) := by
  have hfi_pos (hle : ℓ ≤ n + m) :
      IsRelGenericVS (controllableSetH 𝕜 ℓ n m .freelyInitializable) (sigmaH 𝕜 ℓ n m) := by
    refine (isRelGenericVS_inter_self_iff.mp
      ((isRelGenericVS_prop311SetA 𝕜 ℓ n m).inter (isRelGenericVS_prop311SetB 𝕜 ℓ n m))).mono ?_
    rintro ⟨E, J, Q, B⟩ ⟨⟨hA, hB⟩, hH⟩
    rw [mem_prop311SetA_iff] at hA; rw [mem_prop311SetB_iff] at hB
    rw [mem_controllableSetH_iff, isDAEControllable_freelyInitializable,
      isFreelyInitializable_iff_rank]
    refine ⟨hH, ?_⟩; dsimp only at hA hB ⊢; omega
  have hfi_neg (hgt : n + m < ℓ) :
      IsRelGenericVS (controllableSetH 𝕜 ℓ n m .freelyInitializable)ᶜ (sigmaH 𝕜 ℓ n m) := by
    refine ((isRelGenericVS_prop311SetA 𝕜 ℓ n m).inter
      (isRelGenericVS_prop311SetB 𝕜 ℓ n m)).mono ?_
    rintro ⟨E, J, Q, B⟩ ⟨hA, hB⟩ hmem
    rw [mem_prop311SetA_iff] at hA; rw [mem_prop311SetB_iff] at hB
    rw [mem_controllableSetH_iff, isDAEControllable_freelyInitializable,
      isFreelyInitializable_iff_rank] at hmem
    dsimp only at hA hB hmem; omega
  have himp_pos (hle : ℓ ≤ n + m) :
      IsRelGenericVS (controllableSetH 𝕜 ℓ n m .impulse) (sigmaH 𝕜 ℓ n m) := by
    refine (isRelGenericVS_inter_self_iff.mp
      ((isRelGenericVS_prop311SetB 𝕜 ℓ n m).inter (isRelGenericVS_prop311SetD 𝕜 ℓ n m))).mono ?_
    rintro ⟨E, J, Q, B⟩ ⟨⟨hB, hD⟩, hH⟩
    rw [mem_prop311SetB_iff] at hB; rw [mem_prop311SetD_iff] at hD
    rw [mem_controllableSetH_iff, isDAEControllable_impulse, isImpulseControllable_iff_rank]
    refine ⟨hH, fun Z hZ ↦ ?_⟩
    have hDZ := hD Z hZ
    dsimp only at hB hDZ ⊢; omega
  have himp_neg (hgt : n + m < ℓ) :
      IsRelGenericVS (controllableSetH 𝕜 ℓ n m .impulse)ᶜ (sigmaH 𝕜 ℓ n m) := by
    refine ((isRelGenericVS_prop311SetB 𝕜 ℓ n m).inter
      (isRelGenericVS_prop311SetD 𝕜 ℓ n m)).mono ?_
    rintro ⟨E, J, Q, B⟩ ⟨hB, hD⟩ hmem
    rw [mem_prop311SetB_iff] at hB; rw [mem_prop311SetD_iff] at hD
    rw [mem_controllableSetH_iff, isDAEControllable_impulse, isImpulseControllable_iff_rank]
      at hmem
    obtain ⟨Z, hZ, _⟩ := exists_isKernelBasisMatrix E
    have hDZ := hD Z hZ
    have hZeq := hmem.2 Z hZ
    dsimp only at hB hDZ hZeq; omega
  have hbeh_pos (hne : ℓ ≠ n + m) :
      IsRelGenericVS (controllableSetH 𝕜 ℓ n m .behavioural) (sigmaH 𝕜 ℓ n m) := by
    refine (isRelGenericVS_inter_self_iff.mp ((isRelGenericVS_prop311SetC 𝕜 ℓ n m).inter
      (isRelGenericVS_prop311SetI_of_ne 𝕜 hℓ hn hm hne))).mono ?_
    rintro ⟨E, J, Q, B⟩ ⟨⟨hC, hI⟩, hH⟩
    rw [mem_prop311SetC_iff] at hC; rw [mem_prop311SetI_iff] at hI
    rw [mem_controllableSetH_iff, isDAEControllable_behavioural,
      isBehaviourallyControllable_iff_rank]
    refine ⟨hH, fun z ↦ by simpa [hC] using hI z⟩
  have hbeh_neg (heq : ℓ = n + m) :
      IsRelGenericVS (controllableSetH 𝕜 ℓ n m .behavioural)ᶜ (sigmaH 𝕜 ℓ n m) := by
    refine ((isRelGenericVS_prop311SetC 𝕜 ℓ n m).inter
      (isRelGenericVS_prop311SetI_compl_of_eq 𝕜 hn heq)).mono ?_
    rintro ⟨E, J, Q, B⟩ ⟨hC, hIc⟩ hmem
    rw [mem_prop311SetC_iff] at hC
    rw [mem_controllableSetH_iff, isDAEControllable_behavioural,
      isBehaviourallyControllable_iff_rank] at hmem
    exact hIc (mem_prop311SetI_iff.mpr fun z ↦ by simpa [hC] using hmem.2 z)
  cases c with
  | freelyInitializable =>
    exact ⟨fun h ↦ hfi_pos (by simpa using h), fun h ↦ hfi_neg (by simp at h; omega)⟩
  | impulse =>
    exact ⟨fun h ↦ himp_pos (by simpa using h), fun h ↦ himp_neg (by simp at h; omega)⟩
  | behavioural =>
    exact ⟨fun h ↦ hbeh_pos (by simpa using h), fun h ↦ hbeh_neg (by simpa using h)⟩
  | complete =>
    rw [controllableSetH_complete_eq_inter]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp only [controllabilityDimCond_complete] at h
      exact (hfi_pos h.le).inter (hbeh_pos h.ne)
    · simp only [controllabilityDimCond_complete, not_lt] at h
      rcases eq_or_lt_of_le h with heq | hgt
      · exact (hbeh_neg heq.symm).mono fun _ hS hc ↦ hS hc.2
      · exact (hfi_neg hgt).mono fun _ hS hc ↦ hS hc.1
  | strong =>
    rw [controllableSetH_strong_eq_inter]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp only [controllabilityDimCond_strong] at h
      exact (himp_pos h.le).inter (hbeh_pos h.ne)
    · simp only [controllabilityDimCond_strong, not_lt] at h
      rcases eq_or_lt_of_le h with heq | hgt
      · exact (hbeh_neg heq.symm).mono fun _ hS hc ↦ hS hc.2
      · exact (himp_neg hgt).mono fun _ hS hc ↦ hS hc.1

private lemma isRelGenericVS_controllableSetSDH_aux (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (c : ControllabilityConcept) :
    (controllabilityDimCond c ℓ n m →
      IsRelGenericVS (controllableSetSDH 𝕜 ℓ n m c) (sigmaSDH 𝕜 ℓ n m)) ∧
    (¬ controllabilityDimCond c ℓ n m →
      IsRelGenericVS (controllableSetSDH 𝕜 ℓ n m c)ᶜ (sigmaSDH 𝕜 ℓ n m)) := by
  have hfi_pos (hle : ℓ ≤ n + m) :
      IsRelGenericVS (controllableSetSDH 𝕜 ℓ n m .freelyInitializable) (sigmaSDH 𝕜 ℓ n m) := by
    refine (isRelGenericVS_inter_self_iff.mp ((isRelGenericVS_prop311SetE_sigmaSDH 𝕜 ℓ n m).inter
      (isRelGenericVS_prop311SetF_sigmaSDH 𝕜 ℓ n m))).mono ?_
    rintro ⟨E, J, R, Q, B⟩ ⟨⟨hE, hF⟩, hSDH⟩
    rw [mem_prop311SetE_iff] at hE; rw [mem_prop311SetF_iff] at hF
    rw [mem_controllableSetSDH_iff, isDAEControllable_freelyInitializable,
      isFreelyInitializable_iff_rank]
    refine ⟨hSDH, ?_⟩; dsimp only at hE hF ⊢; omega
  have hfi_neg (hgt : n + m < ℓ) :
      IsRelGenericVS (controllableSetSDH 𝕜 ℓ n m .freelyInitializable)ᶜ (sigmaSDH 𝕜 ℓ n m) := by
    refine ((isRelGenericVS_prop311SetE_sigmaSDH 𝕜 ℓ n m).inter
      (isRelGenericVS_prop311SetF_sigmaSDH 𝕜 ℓ n m)).mono ?_
    rintro ⟨E, J, R, Q, B⟩ ⟨hE, hF⟩ hmem
    rw [mem_prop311SetE_iff] at hE; rw [mem_prop311SetF_iff] at hF
    rw [mem_controllableSetSDH_iff, isDAEControllable_freelyInitializable,
      isFreelyInitializable_iff_rank] at hmem
    dsimp only at hE hF hmem; omega
  have himp_pos (hle : ℓ ≤ n + m) :
      IsRelGenericVS (controllableSetSDH 𝕜 ℓ n m .impulse) (sigmaSDH 𝕜 ℓ n m) := by
    refine (isRelGenericVS_inter_self_iff.mp ((isRelGenericVS_prop311SetF_sigmaSDH 𝕜 ℓ n m).inter
      (isRelGenericVS_prop311SetH_sigmaSDH 𝕜 ℓ n m))).mono ?_
    rintro ⟨E, J, R, Q, B⟩ ⟨⟨hF, hH⟩, hSDH⟩
    rw [mem_prop311SetF_iff] at hF; rw [mem_prop311SetH_iff] at hH
    rw [mem_controllableSetSDH_iff, isDAEControllable_impulse, isImpulseControllable_iff_rank]
    refine ⟨hSDH, fun Z hZ ↦ ?_⟩
    have hHZ := hH Z hZ
    dsimp only at hF hHZ ⊢; omega
  have himp_neg (hgt : n + m < ℓ) :
      IsRelGenericVS (controllableSetSDH 𝕜 ℓ n m .impulse)ᶜ (sigmaSDH 𝕜 ℓ n m) := by
    refine ((isRelGenericVS_prop311SetF_sigmaSDH 𝕜 ℓ n m).inter
      (isRelGenericVS_prop311SetH_sigmaSDH 𝕜 ℓ n m)).mono ?_
    rintro ⟨E, J, R, Q, B⟩ ⟨hF, hH⟩ hmem
    rw [mem_prop311SetF_iff] at hF; rw [mem_prop311SetH_iff] at hH
    rw [mem_controllableSetSDH_iff, isDAEControllable_impulse, isImpulseControllable_iff_rank]
      at hmem
    obtain ⟨Z, hZ, _⟩ := exists_isKernelBasisMatrix E
    have hHZ := hH Z hZ
    have hZeq := hmem.2 Z hZ
    dsimp only at hF hHZ hZeq; omega
  have hbeh_pos (hne : ℓ ≠ n + m) :
      IsRelGenericVS (controllableSetSDH 𝕜 ℓ n m .behavioural) (sigmaSDH 𝕜 ℓ n m) := by
    refine (isRelGenericVS_inter_self_iff.mp ((isRelGenericVS_prop311SetG_sigmaSDH 𝕜 ℓ n m).inter
      (isRelGenericVS_prop311SetJ_sigmaSDH_of_ne 𝕜 hℓ hn hm hne))).mono ?_
    rintro ⟨E, J, R, Q, B⟩ ⟨⟨hG, hJ⟩, hSDH⟩
    rw [mem_prop311SetG_iff] at hG; rw [mem_prop311SetJ_iff] at hJ
    rw [mem_controllableSetSDH_iff, isDAEControllable_behavioural,
      isBehaviourallyControllable_iff_rank]
    refine ⟨hSDH, fun z ↦ by simpa [hG] using hJ z⟩
  have hbeh_neg (heq : ℓ = n + m) :
      IsRelGenericVS (controllableSetSDH 𝕜 ℓ n m .behavioural)ᶜ (sigmaSDH 𝕜 ℓ n m) := by
    refine ((isRelGenericVS_prop311SetG_sigmaSDH 𝕜 ℓ n m).inter
      (isRelGenericVS_prop311SetJ_compl_sigmaSDH_of_eq 𝕜 hn heq)).mono ?_
    rintro ⟨E, J, R, Q, B⟩ ⟨hG, hJc⟩ hmem
    rw [mem_prop311SetG_iff] at hG
    rw [mem_controllableSetSDH_iff, isDAEControllable_behavioural,
      isBehaviourallyControllable_iff_rank] at hmem
    exact hJc (mem_prop311SetJ_iff.mpr fun z ↦ by simpa [hG] using hmem.2 z)
  cases c with
  | freelyInitializable =>
    exact ⟨fun h ↦ hfi_pos (by simpa using h), fun h ↦ hfi_neg (by simp at h; omega)⟩
  | impulse =>
    exact ⟨fun h ↦ himp_pos (by simpa using h), fun h ↦ himp_neg (by simp at h; omega)⟩
  | behavioural =>
    exact ⟨fun h ↦ hbeh_pos (by simpa using h), fun h ↦ hbeh_neg (by simpa using h)⟩
  | complete =>
    rw [controllableSetSDH_complete_eq_inter]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp only [controllabilityDimCond_complete] at h
      exact (hfi_pos h.le).inter (hbeh_pos h.ne)
    · simp only [controllabilityDimCond_complete, not_lt] at h
      rcases eq_or_lt_of_le h with heq | hgt
      · exact (hbeh_neg heq.symm).mono fun _ hS hc ↦ hS hc.2
      · exact (hfi_neg hgt).mono fun _ hS hc ↦ hS hc.1
  | strong =>
    rw [controllableSetSDH_strong_eq_inter]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp only [controllabilityDimCond_strong] at h
      exact (himp_pos h.le).inter (hbeh_pos h.ne)
    · simp only [controllabilityDimCond_strong, not_lt] at h
      rcases eq_or_lt_of_le h with heq | hgt
      · exact (hbeh_neg heq.symm).mono fun _ hS hc ↦ hS hc.2
      · exact (himp_neg hgt).mono fun _ hS hc ↦ hS hc.1

/-! ### Theorem 4.1 (`thm:main_corollary`): Relative Generic Controllability -/

/-- **Theorem 4.1 (`thm:main_corollary`, conservative systems)**: `controllableSetH 𝕜 ℓ n m c` is
relative generic in `sigmaH 𝕜 ℓ n m` if and only if `controllabilityDimCond c ℓ n m`. -/
theorem isRelGenericVS_controllableSetH_iff (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (c : ControllabilityConcept) :
    IsRelGenericVS (controllableSetH 𝕜 ℓ n m c) (sigmaH 𝕜 ℓ n m) ↔
      controllabilityDimCond c ℓ n m := by
  obtain ⟨hpos, hneg⟩ := isRelGenericVS_controllableSetH_aux 𝕜 hℓ hn hm c
  exact ⟨fun h ↦ by_contra fun hnP ↦
    not_isRelGenericVS_of_compl_main (sigmaH_nonempty 𝕜 ℓ n m) (hneg hnP) h, hpos⟩

/-- **Theorem 4.1 (`thm:main_corollary`, conservative complement)**:
`(controllableSetH 𝕜 ℓ n m c)ᶜ` is relative generic in `sigmaH 𝕜 ℓ n m` iff
`¬ controllabilityDimCond c ℓ n m`. -/
theorem isRelGenericVS_controllableSetH_compl_iff (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (c : ControllabilityConcept) :
    IsRelGenericVS (controllableSetH 𝕜 ℓ n m c)ᶜ (sigmaH 𝕜 ℓ n m) ↔
      ¬ controllabilityDimCond c ℓ n m := by
  obtain ⟨hpos, hneg⟩ := isRelGenericVS_controllableSetH_aux 𝕜 hℓ hn hm c
  exact ⟨fun hc hP ↦ not_isRelGenericVS_of_compl_main (sigmaH_nonempty 𝕜 ℓ n m) hc (hpos hP),
    hneg⟩

/-- **Theorem 4.1 (`thm:main_corollary`, dichotomy in `sigmaH`)**:
`controllableSetH` is not relative generic in `sigmaH` iff its complement is relative generic. -/
theorem not_isRelGenericVS_controllableSetH_iff_compl (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (c : ControllabilityConcept) :
    ¬ IsRelGenericVS (controllableSetH 𝕜 ℓ n m c) (sigmaH 𝕜 ℓ n m) ↔
      IsRelGenericVS (controllableSetH 𝕜 ℓ n m c)ᶜ (sigmaH 𝕜 ℓ n m) :=
  (not_congr (isRelGenericVS_controllableSetH_iff 𝕜 hℓ hn hm c)).trans
    (isRelGenericVS_controllableSetH_compl_iff 𝕜 hℓ hn hm c).symm

/-- **Theorem 4.1 (`thm:main_corollary`, semi-dissipative systems)**: `controllableSetSDH` is
relative generic in `sigmaSDH` if and only if `controllabilityDimCond c ℓ n m`. -/
theorem isRelGenericVS_controllableSetSDH_iff (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (c : ControllabilityConcept) :
    IsRelGenericVS (controllableSetSDH 𝕜 ℓ n m c) (sigmaSDH 𝕜 ℓ n m) ↔
      controllabilityDimCond c ℓ n m := by
  obtain ⟨hpos, hneg⟩ := isRelGenericVS_controllableSetSDH_aux 𝕜 hℓ hn hm c
  exact ⟨fun h ↦ by_contra fun hnP ↦
    not_isRelGenericVS_of_compl_main (sigmaSDH_nonempty 𝕜 ℓ n m) (hneg hnP) h, hpos⟩

/-- **Theorem 4.1 (`thm:main_corollary`, semi-dissipative complement)**:
`(controllableSetSDH)ᶜ` is relative generic in `sigmaSDH` iff `¬ controllabilityDimCond c ℓ n m`. -/
theorem isRelGenericVS_controllableSetSDH_compl_iff (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (c : ControllabilityConcept) :
    IsRelGenericVS (controllableSetSDH 𝕜 ℓ n m c)ᶜ (sigmaSDH 𝕜 ℓ n m) ↔
      ¬ controllabilityDimCond c ℓ n m := by
  obtain ⟨hpos, hneg⟩ := isRelGenericVS_controllableSetSDH_aux 𝕜 hℓ hn hm c
  exact ⟨fun hc hP ↦ not_isRelGenericVS_of_compl_main (sigmaSDH_nonempty 𝕜 ℓ n m) hc (hpos hP),
    hneg⟩

/-- **Theorem 4.1 (`thm:main_corollary`, dichotomy in `sigmaSDH`)**:
`controllableSetSDH` is not relative generic in `sigmaSDH` iff its complement is. -/
theorem not_isRelGenericVS_controllableSetSDH_iff_compl (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (c : ControllabilityConcept) :
    ¬ IsRelGenericVS (controllableSetSDH 𝕜 ℓ n m c) (sigmaSDH 𝕜 ℓ n m) ↔
      IsRelGenericVS (controllableSetSDH 𝕜 ℓ n m c)ᶜ (sigmaSDH 𝕜 ℓ n m) :=
  (not_congr (isRelGenericVS_controllableSetSDH_iff 𝕜 hℓ hn hm c)).trans
    (isRelGenericVS_controllableSetSDH_compl_iff 𝕜 hℓ hn hm c).symm

private lemma controllableSetDH_inter_sigmaDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ)
    (c : ControllabilityConcept) :
    controllableSetDH 𝕜 ℓ n m c ∩ sigmaDH 𝕜 ℓ n m =
      controllableSetSDH 𝕜 ℓ n m c ∩ sigmaDH 𝕜 ℓ n m := by
  ext S; simp only [Set.mem_inter_iff, controllableSetDH_def, controllableSetSDH_def,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨_, hc⟩, hD⟩ ↦ ⟨⟨sigmaDH_subset_sigmaSDH hD, hc⟩, hD⟩,
    fun ⟨⟨_, hc⟩, hD⟩ ↦ ⟨⟨hD, hc⟩, hD⟩⟩

private lemma controllableSetDH_compl_inter_sigmaDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ)
    (c : ControllabilityConcept) :
    (controllableSetDH 𝕜 ℓ n m c)ᶜ ∩ sigmaDH 𝕜 ℓ n m =
      (controllableSetSDH 𝕜 ℓ n m c)ᶜ ∩ sigmaDH 𝕜 ℓ n m := by
  ext S; simp only [Set.mem_inter_iff, Set.mem_compl_iff, controllableSetDH_def,
    controllableSetSDH_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hc, hD⟩ ↦ ⟨fun ⟨_, hc'⟩ ↦ hc ⟨hD, hc'⟩, hD⟩,
    fun ⟨hc, hD⟩ ↦ ⟨fun ⟨_, hc'⟩ ↦ hc ⟨sigmaDH_subset_sigmaSDH hD, hc'⟩, hD⟩⟩

/-- **Theorem 4.1 (`thm:main_corollary`, strictly dissipative systems)**: `controllableSetDH` is
relative generic in `sigmaDH` if and only if `controllabilityDimCond c ℓ n m`. -/
theorem isRelGenericVS_controllableSetDH_iff (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (c : ControllabilityConcept) :
    IsRelGenericVS (controllableSetDH 𝕜 ℓ n m c) (sigmaDH 𝕜 ℓ n m) ↔
      controllabilityDimCond c ℓ n m := by
  rw [isRelGenericVS_inter_self_iff, controllableSetDH_inter_sigmaDH,
    ← isRelGenericVS_inter_self_iff, ← isRelGenericVS_iff_sigmaSDH_sigmaDH]
  exact isRelGenericVS_controllableSetSDH_iff 𝕜 hℓ hn hm c

/-- **Theorem 4.1 (`thm:main_corollary`, strictly dissipative complement)**:
`(controllableSetDH)ᶜ` is relative generic in `sigmaDH` iff `¬ controllabilityDimCond c ℓ n m`. -/
theorem isRelGenericVS_controllableSetDH_compl_iff (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (c : ControllabilityConcept) :
    IsRelGenericVS (controllableSetDH 𝕜 ℓ n m c)ᶜ (sigmaDH 𝕜 ℓ n m) ↔
      ¬ controllabilityDimCond c ℓ n m := by
  rw [isRelGenericVS_inter_self_iff, controllableSetDH_compl_inter_sigmaDH,
    ← isRelGenericVS_inter_self_iff, ← isRelGenericVS_iff_sigmaSDH_sigmaDH]
  exact isRelGenericVS_controllableSetSDH_compl_iff 𝕜 hℓ hn hm c

/-- **Theorem 4.1 (`thm:main_corollary`, dichotomy in `sigmaDH`)**:
`controllableSetDH` is not relative generic in `sigmaDH` iff its complement is relative generic. -/
theorem not_isRelGenericVS_controllableSetDH_iff_compl (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (c : ControllabilityConcept) :
    ¬ IsRelGenericVS (controllableSetDH 𝕜 ℓ n m c) (sigmaDH 𝕜 ℓ n m) ↔
      IsRelGenericVS (controllableSetDH 𝕜 ℓ n m c)ᶜ (sigmaDH 𝕜 ℓ n m) :=
  (not_congr (isRelGenericVS_controllableSetDH_iff 𝕜 hℓ hn hm c)).trans
    (isRelGenericVS_controllableSetDH_compl_iff 𝕜 hℓ hn hm c).symm

/-! ### Unconstrained Genericity, Repaired Corollary 4.2 (`Cor:contr-DAE-pH`), and Disproof -/

private lemma isGenericVS_controllableSet_aux (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (c : ControllabilityConcept) :
    (controllabilityDimCond c ℓ n m → IsGenericVS (controllableSet 𝕜 ℓ n m c)) ∧
    (¬ controllabilityDimCond c ℓ n m → IsGenericVS (controllableSet 𝕜 ℓ n m c)ᶜ) := by
  have inter_gen {S₁ S₂ : Set (DAETuple 𝕜 ℓ n m)} (h₁ : IsGenericVS S₁) (h₂ : IsGenericVS S₂) :
      IsGenericVS (S₁ ∩ S₂) :=
    isRelGenericVS_univ_iff_isGenericVS.mp
      ((isRelGenericVS_univ_iff_isGenericVS.mpr h₁).inter
        (isRelGenericVS_univ_iff_isGenericVS.mpr h₂))
  have mono_gen {S₁ S₂ : Set (DAETuple 𝕜 ℓ n m)} (h₁ : IsGenericVS S₁) (hsub : S₁ ⊆ S₂) :
      IsGenericVS S₂ :=
    isRelGenericVS_univ_iff_isGenericVS.mp ((isRelGenericVS_univ_iff_isGenericVS.mpr h₁).mono hsub)
  have hfi_pos (hle : ℓ ≤ n + m) :
      IsGenericVS (controllableSet 𝕜 ℓ n m .freelyInitializable) := by
    refine mono_gen (inter_gen (isGenericVS_dae_rank_eb 𝕜 ℓ n m)
      (isGenericVS_dae_rank_eab 𝕜 ℓ n m)) ?_
    rintro S ⟨hEB, hEAB⟩
    simp only [Set.mem_ofPred_eq] at hEB hEAB
    rw [mem_controllableSet_iff, isDAEControllable_freelyInitializable,
      isFreelyInitializable_iff_rank]
    omega
  have hfi_neg (hgt : n + m < ℓ) :
      IsGenericVS (controllableSet 𝕜 ℓ n m .freelyInitializable)ᶜ := by
    refine mono_gen (inter_gen (isGenericVS_dae_rank_eb 𝕜 ℓ n m)
      (isGenericVS_dae_rank_eab 𝕜 ℓ n m)) ?_
    rintro S ⟨hEB, hEAB⟩ hmem
    simp only [Set.mem_ofPred_eq] at hEB hEAB
    rw [mem_controllableSet_iff, isDAEControllable_freelyInitializable,
      isFreelyInitializable_iff_rank] at hmem
    omega
  have himp_pos (hle : ℓ ≤ n + m) : IsGenericVS (controllableSet 𝕜 ℓ n m .impulse) := by
    refine mono_gen (inter_gen (isGenericVS_dae_rank_eab 𝕜 ℓ n m)
      (isGenericVS_dae_rank_kernel 𝕜 ℓ n m)) ?_
    rintro S ⟨hEAB, hK⟩
    simp only [Set.mem_ofPred_eq] at hEAB hK
    rw [mem_controllableSet_iff, isDAEControllable_impulse, isImpulseControllable_iff_rank]
    intro Z hZ; have hKZ := hK Z hZ; omega
  have himp_neg (hgt : n + m < ℓ) : IsGenericVS (controllableSet 𝕜 ℓ n m .impulse)ᶜ := by
    refine mono_gen (inter_gen (isGenericVS_dae_rank_eab 𝕜 ℓ n m)
      (isGenericVS_dae_rank_kernel 𝕜 ℓ n m)) ?_
    rintro S ⟨hEAB, hK⟩ hmem
    simp only [Set.mem_ofPred_eq] at hEAB hK
    rw [mem_controllableSet_iff, isDAEControllable_impulse, isImpulseControllable_iff_rank]
      at hmem
    obtain ⟨Z, hZ, _⟩ := exists_isKernelBasisMatrix S.1
    have hKZ := hK Z hZ; have hZeq := hmem Z hZ; omega
  have hbeh_pos (hne : ℓ ≠ n + m) : IsGenericVS (controllableSet 𝕜 ℓ n m .behavioural) := by
    refine mono_gen (inter_gen (isGenericVS_dae_rank_ratFunc 𝕜 ℓ n m)
      (isGenericVS_dae_pencil_of_ne 𝕜 hℓ hn hm hne)) ?_
    rintro ⟨E, A, B⟩ ⟨hR, hP⟩
    simp only [Set.mem_ofPred_eq] at hR hP
    rw [mem_controllableSet_iff, isDAEControllable_behavioural,
      isBehaviourallyControllable_iff_rank]
    exact fun z ↦ by simpa [hR] using hP z
  have hbeh_neg (heq : ℓ = n + m) : IsGenericVS (controllableSet 𝕜 ℓ n m .behavioural)ᶜ := by
    refine mono_gen (inter_gen (isGenericVS_dae_rank_ratFunc 𝕜 ℓ n m)
      (isGenericVS_dae_pencil_compl_of_eq 𝕜 hn heq)) ?_
    rintro ⟨E, A, B⟩ ⟨hR, hPc⟩ hmem
    simp only [Set.mem_ofPred_eq] at hR
    rw [mem_controllableSet_iff, isDAEControllable_behavioural,
      isBehaviourallyControllable_iff_rank] at hmem
    exact hPc fun z ↦ by simpa [hR] using hmem z
  cases c with
  | freelyInitializable =>
    exact ⟨fun h ↦ hfi_pos (by simpa using h), fun h ↦ hfi_neg (by simp at h; omega)⟩
  | impulse =>
    exact ⟨fun h ↦ himp_pos (by simpa using h), fun h ↦ himp_neg (by simp at h; omega)⟩
  | behavioural =>
    exact ⟨fun h ↦ hbeh_pos (by simpa using h), fun h ↦ hbeh_neg (by simpa using h)⟩
  | complete =>
    rw [controllableSet_complete_eq_inter]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp only [controllabilityDimCond_complete] at h
      exact inter_gen (hfi_pos h.le) (hbeh_pos h.ne)
    · simp only [controllabilityDimCond_complete, not_lt] at h
      rcases eq_or_lt_of_le h with heq | hgt
      · exact mono_gen (hbeh_neg heq.symm) fun _ hS hc ↦ hS hc.2
      · exact mono_gen (hfi_neg hgt) fun _ hS hc ↦ hS hc.1
  | strong =>
    rw [controllableSet_strong_eq_inter]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp only [controllabilityDimCond_strong] at h
      exact inter_gen (himp_pos h.le) (hbeh_pos h.ne)
    · simp only [controllabilityDimCond_strong, not_lt] at h
      rcases eq_or_lt_of_le h with heq | hgt
      · exact mono_gen (hbeh_neg heq.symm) fun _ hS hc ↦ hS hc.2
      · exact mono_gen (himp_neg hgt) fun _ hS hc ↦ hS hc.1

/-- Unconstrained DAE systems (`DAETuple`) are generically controllable in the sense of Wonham if
and only if `controllabilityDimCond c ℓ n m` (`[IlchKirc21]`, Theorem 2.3). -/
theorem isGenericVS_controllableSet_iff (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (c : ControllabilityConcept) :
    IsGenericVS (controllableSet 𝕜 ℓ n m c) ↔ controllabilityDimCond c ℓ n m :=
  (isGenericVS_iff_isGenericVS_compl_helper
    (isGenericVS_controllableSet_aux 𝕜 hℓ hn hm c).1
    (isGenericVS_controllableSet_aux 𝕜 hℓ hn hm c).2).1

/-- Complement of `controllableSet` is generically violated in `DAETuple` if and only if
`¬ controllabilityDimCond c ℓ n m` (`[IlchKirc21]`, Theorem 2.3). -/
theorem isGenericVS_controllableSet_compl_iff (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (c : ControllabilityConcept) :
    IsGenericVS (controllableSet 𝕜 ℓ n m c)ᶜ ↔ ¬ controllabilityDimCond c ℓ n m :=
  (isGenericVS_iff_isGenericVS_compl_helper
    (isGenericVS_controllableSet_aux 𝕜 hℓ hn hm c).1
    (isGenericVS_controllableSet_aux 𝕜 hℓ hn hm c).2).2

/-- **Repaired Corollary 4.2 (`Cor:contr-DAE-pH`, conservative)**: unconstrained descriptor systems
are generically controllable iff conservative port-Hamiltonian systems are relative generically
controllable in `sigmaH`. -/
theorem cor42_controllability_equiv_H (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (c : ControllabilityConcept) :
    IsGenericVS (controllableSet 𝕜 ℓ n m c) ↔
      IsRelGenericVS (controllableSetH 𝕜 ℓ n m c) (sigmaH 𝕜 ℓ n m) :=
  (isGenericVS_controllableSet_iff 𝕜 hℓ hn hm c).trans
    (isRelGenericVS_controllableSetH_iff 𝕜 hℓ hn hm c).symm

/-- **Repaired Corollary 4.2 (`Cor:contr-DAE-pH`, semi-dissipative)**: unconstrained descriptor
systems are generically controllable iff semi-dissipative port-Hamiltonian systems are relative
generically controllable in `sigmaSDH`. -/
theorem cor42_controllability_equiv_SDH (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (c : ControllabilityConcept) :
    IsGenericVS (controllableSet 𝕜 ℓ n m c) ↔
      IsRelGenericVS (controllableSetSDH 𝕜 ℓ n m c) (sigmaSDH 𝕜 ℓ n m) :=
  (isGenericVS_controllableSet_iff 𝕜 hℓ hn hm c).trans
    (isRelGenericVS_controllableSetSDH_iff 𝕜 hℓ hn hm c).symm

/-- **Repaired Corollary 4.2 (`Cor:contr-DAE-pH`, strictly dissipative)**: unconstrained descriptor
systems are generically controllable iff strictly dissipative port-Hamiltonian systems are relative
generically controllable in `sigmaDH`. -/
theorem cor42_controllability_equiv_DH (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (c : ControllabilityConcept) :
    IsGenericVS (controllableSet 𝕜 ℓ n m c) ↔
      IsRelGenericVS (controllableSetDH 𝕜 ℓ n m c) (sigmaDH 𝕜 ℓ n m) :=
  (isGenericVS_controllableSet_iff 𝕜 hℓ hn hm c).trans
    (isRelGenericVS_controllableSetDH_iff 𝕜 hℓ hn hm c).symm

/-- Helper: any subset of `{x | L x = 0}` for a nonzero real-linear functional `L` on a
finite-dimensional real vector space `E` is never Wonham-generic in `E`. -/
theorem not_isGenericVS_of_linear_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] ℝ) (hne : ∃ x₀ : E, L x₀ ≠ 0)
    {S : Set E} (hS : S ⊆ { x | L x = 0 }) : ¬ IsGenericVS S := fun hgen ↦ by
  have hO : IsZariskiOpenVS { x : E | L x ≠ 0 } :=
    (IsRealPolyMap.of_linearMap L).isZariskiOpenVS_ne_zero
  obtain ⟨x₀, hx₀⟩ := hne
  have hOgen : IsRelGenericVS { x : E | L x ≠ 0 } Set.univ :=
    isRelGenericVS_univ_iff_isGenericVS.mpr
      (isGenericVS_iff_exists_zariskiOpenVS_nonempty.mpr ⟨_, hO, ⟨x₀, hx₀⟩, Subset.rfl⟩)
  have hSgen : IsRelGenericVS S Set.univ := isRelGenericVS_univ_iff_isGenericVS.mpr hgen
  obtain ⟨y, hyO, hyS⟩ := (hOgen.inter hSgen).nonempty_inter (Set.univ_nonempty (α := E))
  exact hyO.1 (hS hyO.2)

private lemma rclike_re_diag_zero_of_skew {𝕜 : Type*} [RCLike 𝕜] {ℓ : ℕ}
    {J : Matrix (Fin ℓ) (Fin ℓ) 𝕜} (hJ : J = -Jᴴ) (i : Fin ℓ) : RCLike.re (J i i) = 0 := by
  have h := congrArg (fun M ↦ RCLike.re (M i i)) hJ
  simp only [Matrix.neg_apply, Matrix.conjTranspose_apply, map_neg, RCLike.star_def,
    RCLike.conj_re] at h
  linarith

/-- Whenever `0 < ℓ`, `sigmaH 𝕜 ℓ n m` is never Wonham-generic in `ConservativePHTuple`. -/
theorem not_isGenericVS_sigmaH (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ} (hℓ : 0 < ℓ) :
    ¬ IsGenericVS (sigmaH 𝕜 ℓ n m) := by
  let i₀ : Fin ℓ := ⟨0, hℓ⟩
  let L : ConservativePHTuple 𝕜 ℓ n m →ₗ[ℝ] ℝ :=
    { toFun := fun S ↦ RCLike.re (S.2.1 i₀ i₀)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp [RCLike.smul_re] }
  refine not_isGenericVS_of_linear_eq_zero L ⟨(0, 1, 0, 0), by simp [L]⟩ ?_
  rintro ⟨E, J, Q, B⟩ hH; rw [mem_sigmaH_iff] at hH
  exact rclike_re_diag_zero_of_skew hH.1 i₀

/-- Whenever `0 < ℓ`, `sigmaSDH 𝕜 ℓ n m` is never Wonham-generic in `DissipativePHTuple`. -/
theorem not_isGenericVS_sigmaSDH (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ} (hℓ : 0 < ℓ) :
    ¬ IsGenericVS (sigmaSDH 𝕜 ℓ n m) := by
  let i₀ : Fin ℓ := ⟨0, hℓ⟩
  let L : DissipativePHTuple 𝕜 ℓ n m →ₗ[ℝ] ℝ :=
    { toFun := fun S ↦ RCLike.re (S.2.1 i₀ i₀)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp [RCLike.smul_re] }
  refine not_isGenericVS_of_linear_eq_zero L ⟨(0, 1, 0, 0, 0), by simp [L]⟩ ?_
  rintro ⟨E, J, R, Q, B⟩ hSDH; rw [mem_sigmaSDH_iff] at hSDH
  exact rclike_re_diag_zero_of_skew hSDH.1 i₀

/-- **Erratum #4 Disproof (`Cor:contr-DAE-pH`, conservative)**: whenever `0 < ℓ`,
`controllableSetH 𝕜 ℓ n m c` is never Wonham-generic in ambient `ConservativePHTuple`. -/
theorem not_isGenericVS_controllableSetH (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ} (hℓ : 0 < ℓ)
    (c : ControllabilityConcept) : ¬ IsGenericVS (controllableSetH 𝕜 ℓ n m c) := fun h ↦
  not_isGenericVS_sigmaH 𝕜 hℓ <| isRelGenericVS_univ_iff_isGenericVS.mp
    ((isRelGenericVS_univ_iff_isGenericVS.mpr h).mono fun _ hS ↦
      (mem_controllableSetH_iff.mp hS).1)

/-- **Erratum #4 Disproof (`Cor:contr-DAE-pH`, semi-dissipative)**: whenever `0 < ℓ`,
`controllableSetSDH 𝕜 ℓ n m c` is never Wonham-generic in ambient `DissipativePHTuple`. -/
theorem not_isGenericVS_controllableSetSDH (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ} (hℓ : 0 < ℓ)
    (c : ControllabilityConcept) : ¬ IsGenericVS (controllableSetSDH 𝕜 ℓ n m c) := fun h ↦
  not_isGenericVS_sigmaSDH 𝕜 hℓ <| isRelGenericVS_univ_iff_isGenericVS.mp
    ((isRelGenericVS_univ_iff_isGenericVS.mpr h).mono fun _ hS ↦
      (mem_controllableSetSDH_iff.mp hS).1)

/-- **Erratum #4 Disproof (`Cor:contr-DAE-pH`, strictly dissipative)**: whenever `0 < ℓ`,
`controllableSetDH 𝕜 ℓ n m c` is never Wonham-generic in ambient `DissipativePHTuple`. -/
theorem not_isGenericVS_controllableSetDH (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ} (hℓ : 0 < ℓ)
    (c : ControllabilityConcept) : ¬ IsGenericVS (controllableSetDH 𝕜 ℓ n m c) := fun h ↦
  not_isGenericVS_sigmaSDH 𝕜 hℓ <| isRelGenericVS_univ_iff_isGenericVS.mp
    ((isRelGenericVS_univ_iff_isGenericVS.mpr h).mono fun _ hS ↦
      sigmaDH_subset_sigmaSDH (mem_controllableSetDH_iff.mp hS).1)

/-- **Erratum #4 Counterexample (`Cor:contr-DAE-pH` at `(ℓ, n, m) = (1, 1, 1)`)**: under standard
Lean axioms, for every `c : ControllabilityConcept`, conservative (and dissipative) port-Hamiltonian
systems are NOT generically controllable (`¬ IsGenericVS`), even though both relative generic
controllability in `sigmaH`/`sigmaSDH`/`sigmaDH` AND generic controllability of unconstrained
systems in `DAETuple` hold, refuting the literal swapped equivalence in `Cor:contr-DAE-pH`. -/
theorem exists_counterexample_cor42_literal (𝕜 : Type*) [RCLike 𝕜] (c : ControllabilityConcept) :
    (sigmaH 𝕜 1 1 1).Nonempty ∧ (sigmaSDH 𝕜 1 1 1).Nonempty ∧ (sigmaDH 𝕜 1 1 1).Nonempty ∧
      ¬ IsGenericVS (controllableSetH 𝕜 1 1 1 c) ∧
      ¬ IsGenericVS (controllableSetSDH 𝕜 1 1 1 c) ∧
      ¬ IsGenericVS (controllableSetDH 𝕜 1 1 1 c) ∧
      IsRelGenericVS (controllableSetH 𝕜 1 1 1 c) (sigmaH 𝕜 1 1 1) ∧
      IsRelGenericVS (controllableSetSDH 𝕜 1 1 1 c) (sigmaSDH 𝕜 1 1 1) ∧
      IsRelGenericVS (controllableSetDH 𝕜 1 1 1 c) (sigmaDH 𝕜 1 1 1) ∧
      IsGenericVS (controllableSet 𝕜 1 1 1 c) := by
  have h1 : (0 : ℕ) < 1 := by decide
  have hdim : controllabilityDimCond c 1 1 1 := by cases c <;> simp
  refine ⟨sigmaH_nonempty 𝕜 1 1 1, sigmaSDH_nonempty 𝕜 1 1 1, sigmaDH_nonempty 𝕜 1 1 1,
    not_isGenericVS_controllableSetH 𝕜 h1 c, not_isGenericVS_controllableSetSDH 𝕜 h1 c,
    not_isGenericVS_controllableSetDH 𝕜 h1 c,
    (isRelGenericVS_controllableSetH_iff 𝕜 h1 h1 h1 c).mpr hdim,
    (isRelGenericVS_controllableSetSDH_iff 𝕜 h1 h1 h1 c).mpr hdim,
    (isRelGenericVS_controllableSetDH_iff 𝕜 h1 h1 h1 c).mpr hdim,
    (isGenericVS_controllableSet_iff 𝕜 h1 h1 h1 c).mpr hdim⟩

/-- Non-vacuity of `controllableSet`, `controllableSetH`, `controllableSetSDH`, and
`controllableSetDH`: every `(1, 1, 1)` controllable-set instance is non-empty. -/
theorem controllableSets_nonempty_111 (𝕜 : Type*) [RCLike 𝕜] (c : ControllabilityConcept) :
    (controllableSet 𝕜 1 1 1 c).Nonempty ∧ (controllableSetH 𝕜 1 1 1 c).Nonempty ∧
      (controllableSetSDH 𝕜 1 1 1 c).Nonempty ∧ (controllableSetDH 𝕜 1 1 1 c).Nonempty := by
  have hce := exists_counterexample_cor42_literal 𝕜 c
  have hda : IsRelGenericVS (controllableSet 𝕜 1 1 1 c) Set.univ :=
    isRelGenericVS_univ_iff_isGenericVS.mpr hce.2.2.2.2.2.2.2.2.2
  exact ⟨(hda.nonempty_inter Set.univ_nonempty).left,
    (hce.2.2.2.2.2.2.1.nonempty_inter hce.1).left,
    (hce.2.2.2.2.2.2.2.1.nonempty_inter hce.2.1).left,
    (hce.2.2.2.2.2.2.2.2.1.nonempty_inter hce.2.2.1).left⟩

end Papers.arxiv_2302_05156
