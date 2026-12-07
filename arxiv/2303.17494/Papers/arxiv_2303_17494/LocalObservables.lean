module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Granet, "Wavelet representation of
   hardcore bosons", arXiv:2303.17494 (v2), https://arxiv.org/abs/2303.17494, DOI:
   https://doi.org/10.1088/1742-5468/ad082c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17494.Theorem2RDM
public import Papers.arxiv_2303_17494.ExactDynamics

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Local Box Observables, Density Correlations, and Inter-Box Green's Function (§4.2, §4.4, §5.4.2)

Formalizes the local and inter-box observable representations in terms of the cumulative reduced
density matrix `ρ_S^{cumul}` and `ψ_t` from Sections 4.2, 4.4, and 5.4.2 of Etienne Granet,
*"Wavelet representation of hardcore bosons"*, `arXiv:2303.17494v2`, under standard Lean axioms:

1. **Box particle-content observable `O_b(w)` (§4.2 Eqs. 618, 622 & §5.4.2 Eq. 973)**:
   `boxObsEig`, `boxObsExpectationState`, `boxObsExpectationState_eq_cumulativeRDM`,
   `effectiveRootDensity`, and `evolvedBoxObsExpectation_eq_effectiveRootDensity`.
2. **Two-box product observable `⟨O_{b₁}(w₁) O_{b₂}(w₂)⟩` (§4.4.1, Eq. 699)**:
   `twoBoxObsExpectationState`, `twoBoxObsExpectationState_eq_cumulativeRDM`, and
   `evolvedTwoBoxObsExpectation_eq_det`.
3. **Density two-point function `⟨φ†(x)φ(x)φ†(y)φ(y)⟩` (§4.2 Eqs. 607, 611 & §5.4.2 Eqs. 978,
   988, 998)**: `onePointDensity`, `twoPointDensity`, physical single-particle normalization
   `onePointDensity_singleParticle`, two-particle wavefunction match
   `twoPointDensity_twoParticle_eq_wavefunction_normSq`, `n = 2` counterexample
   `twoPointDensity_eq611_counterexample` to the `1 / L^2` prefactor, and exact `2 × 2` determinant
   factorization `twoPointDensity_det_factorization` (`Eq. 978 → Eq. 988`).
4. **Inter-box boundary single-particle Green's function (§4.4.2, Eqs. 706, 711, 718, 722)**:
   `boxLeftBoundary`, `boundaryGreenFromCumul`, `boundaryGreenFromPsi`, exact equivalence
   `boundaryGreenFromCumul_eq_fromPsi`, and `boundaryGreen_eq711_counterexample` refuting the
   `1 / L` prefactor at `n = 2`.

## Source correspondence

In `main.tex` (`arXiv:2303.17494v2`):
* §4.2, `Eqs. (607, 611)`: `onePointDensity`, `twoPointDensity`,
  `twoPointDensity_twoParticle_eq_wavefunction_normSq`, `twoPointDensity_eq611_counterexample`.
* §4.2, `Eqs. (618, 622)`: `boxObsEig`, `boxObsExpectationState`,
  `boxObsExpectationState_eq_cumulativeRDM`.
* §4.4.1, `Eq. (699)`: `twoBoxObsExpectationState`, `twoBoxObsExpectationState_eq_cumulativeRDM`,
  `evolvedTwoBoxObsExpectation_eq_det`.
* §4.4.2, `Eqs. (706, 711, 718, 722)`: `boxLeftBoundary`, `boundaryGreenFromCumul`,
  `boundaryGreenFromPsi`, `boundaryGreenFromCumul_eq_fromPsi`,
  `boundaryGreen_eq711_counterexample`.
* §5.4.2, `Eqs. (973, 978, 988, 998)`: `effectiveRootDensity`,
  `evolvedBoxObsExpectation_eq_effectiveRootDensity`, `twoPointDensity_det_factorization`.

## Formalization Notes

* `Eqs. (611, 978, 988, 998)` write `1 / L^2` instead of `(n / L)^2` because each box wavelet mode
  has amplitude `√(n / L)`, not `1 / √L` (`twoPointDensity_eq611_counterexample`).
* `L708` writes `x = (b₁ - 1) n / L` instead of `(b₁ - 1) L / n`, `Eqs. (711, 718, 722)` write
  `1 / L` instead of `n / L` (`boundaryGreen_eq711_counterexample`), and `Eq. (722)` sums `q = 1..M`
  instead of `q = 1..N` with transposed `ψ_t` arguments.
* `Eqs. (973, 978)` inherit the transposed `ψ_t(α_q, β̄)` argument order from `Eq. (633)`, and
  `Eq. (989)` writes `δ, δ' ∈ K` instead of `K_box`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology InnerProductSpace

namespace Papers.arxiv_2303_17494

/-! ### 1. Box Particle-Content Observable `O_b(w)` (§4.2 Eqs. 618, 622 & §5.4.2 Eq. 973) -/

/-- Eigenvalue of the diagonal box observable `O_b(w)` on a sorted `N`-particle wavelet state
`α` (`main.tex` `Eq. 618`). -/
def boxObsEig {n N : ℕ} (b : Fin n) (w : WaveletMode n → ℂ)
    (α : {α : Fin N → WaveletMode n // StrictMono α}) : ℂ :=
  ∑ i : Fin N, if (α.1 i).box = b then w (α.1 i) else 0

theorem boxObsEig_def {n N : ℕ} (b : Fin n) (w : WaveletMode n → ℂ)
    (α : {α : Fin N → WaveletMode n // StrictMono α}) :
    boxObsEig b w α = ∑ i : Fin N, if (α.1 i).box = b then w (α.1 i) else 0 := by rfl

@[simp, grind =]
theorem boxObsEig_apply {n N : ℕ} (b : Fin n) (w : WaveletMode n → ℂ)
    (α : {α : Fin N → WaveletMode n // StrictMono α}) :
    boxObsEig b w α = ∑ i : Fin N, if (α.1 i).box = b then w (α.1 i) else 0 := by rfl

/-- Expectation value `⟨Ψ | O_b(w) | Ψ⟩` in a state `Ψ ∈ SlaterSector n N` (`Eq. 618`). -/
def boxObsExpectationState {n N : ℕ} (b : Fin n) (w : WaveletMode n → ℂ)
    (Ψ : SlaterSector n N) : ℂ :=
  ∑' α : {α : Fin N → WaveletMode n // StrictMono α},
    ((‖⟪slaterBasis n N α, Ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * boxObsEig b w α

theorem boxObsExpectationState_def {n N : ℕ} (b : Fin n) (w : WaveletMode n → ℂ)
    (Ψ : SlaterSector n N) :
    boxObsExpectationState b w Ψ =
      ∑' α : {α : Fin N → WaveletMode n // StrictMono α},
        ((‖⟪slaterBasis n N α, Ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * boxObsEig b w α := by rfl

/-- Effective root density `ρ_{b, t}(β̄) = ∑_{q=1}^N |ψ_t(β̄, α_q)|^2` (`Eq. 973`, repaired to
match the Theorem 2 argument order `Eq. 682`). -/
def effectiveRootDensity (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α}) (u : WaveletMode n) : ℝ :=
  ∑ q : Fin N, ‖dressedPsi L hL hn hv t u (α₀.1 q)‖ ^ 2

theorem effectiveRootDensity_def (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α}) (u : WaveletMode n) :
    effectiveRootDensity L hL hn hv t α₀ u =
      ∑ q : Fin N, ‖dressedPsi L hL hn hv t u (α₀.1 q)‖ ^ 2 := by rfl

private lemma summable_norm_inner_slaterBasis_sq {n N : ℕ} (Ψ : SlaterSector n N) :
    Summable fun α : {α : Fin N → WaveletMode n // StrictMono α} ↦
      ‖⟪slaterBasis n N α, Ψ⟫_ℂ‖ ^ 2 := by
  have h := ((slaterBasis n N).hasSum_inner_mul_inner Ψ Ψ).mapL Complex.reCLM
  exact h.summable.congr fun α ↦ by
    rw [Complex.reCLM_apply, ← inner_conj_symm Ψ, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]

private def sortedTuple {n M N : ℕ} (hLe : M ≤ N) (x : Fin M → WaveletMode n)
    (R : Fin (N - M) → WaveletMode n) (hInj : Function.Injective (appendModes hLe x R)) :
    {α : Fin N → WaveletMode n // StrictMono α} :=
  ((Matrix.strictMonoProdPermEquivInjective N (WaveletMode n)).symm
    ⟨appendModes hLe x R, hInj⟩).1

private lemma rdmTerm_diag_eq {n M N : ℕ} (Ψ : SlaterSector n N) (hLe : M ≤ N)
    (x : Fin M → WaveletMode n) (R : Fin (N - M) → WaveletMode n) :
    rdmTerm Ψ hLe x x R =
      if h : Function.Injective (appendModes hLe x R) then
        ((‖⟪slaterBasis n N (sortedTuple hLe x R h), Ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ)
      else 0 := by
  rw [rdmTerm_def]
  by_cases h : Function.Injective (appendModes hLe x R)
  · rw [dite_eq_left h]
    set β := sortedTuple hLe x R h
    set σ := ((Matrix.strictMonoProdPermEquivInjective N (WaveletMode n)).symm
      ⟨appendModes hLe x R, h⟩).2
    have hcomp : appendModes hLe x R = β.1 ∘ σ := strictMonoProdPerm_apply_symm h
    rw [slaterModeVec_of_injective β σ hcomp, inner_smul_left, map_mul, Complex.conj_conj]
    have hsign :
        starRingEnd ℂ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
      rw [map_intCast]
      exact_mod_cast (by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs] :
        (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1)
    calc (starRingEnd ℂ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ⟪slaterBasis n N β, Ψ⟫_ℂ) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * starRingEnd ℂ ⟪slaterBasis n N β, Ψ⟫_ℂ)
        = (starRingEnd ℂ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
          (⟪slaterBasis n N β, Ψ⟫_ℂ * starRingEnd ℂ ⟪slaterBasis n N β, Ψ⟫_ℂ) := by ring
      _ = ((‖⟪slaterBasis n N β, Ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [hsign, one_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · rw [dite_eq_right h, slaterModeVec_eq_zero_of_not_injective h, inner_zero_left, zero_mul]

private lemma strictMono_eq_of_range_eq {α : Type*} [LinearOrder α] {k : ℕ}
    {f g : Fin k → α} (hf : StrictMono f) (hg : StrictMono g) (hr : Set.range f = Set.range g) :
    f = g := by
  have hind : ∀ m : ℕ, ∀ hm : m < k, f ⟨m, hm⟩ = g ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let i : Fin k := ⟨m, hm⟩
      have hfi : f i ∈ Set.range g := hr ▸ ⟨i, rfl⟩
      rcases hfi with ⟨j, hj⟩
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · have hih := ih j.val hlt j.isLt
        have hltf : f j < f i := hf hlt
        rw [hih, hj] at hltf
        exact absurd hltf (lt_irrefl _)
      · exact hj.symm
      · have hgi : g i ∈ Set.range f := hr.symm ▸ ⟨i, rfl⟩
        rcases hgi with ⟨l, hl⟩
        have hltg : g i < g j := hg hgt
        rw [← hl, hj] at hltg
        have hli : l < i := hf.lt_iff_lt.mp hltg
        have hih := ih l.val hli l.isLt
        rw [hih] at hl
        exact absurd (hg.injective hl) (ne_of_lt hli)
  funext i
  exact hind i.val i.isLt

private def removeOneSlot {n N : ℕ} (hN : 1 ≤ N)
    (α : {α : Fin N → WaveletMode n // StrictMono α}) (i : Fin N) :
    {R : Fin (N - 1) → WaveletMode n // StrictMono R} :=
  let eN : Fin (N - 1 + 1) ≃ Fin N := finCongr (by omega)
  let i' : Fin (N - 1 + 1) := eN.symm i
  ⟨fun j ↦ α.1 (eN (i'.succAbove j)), fun a b hab ↦
    α.2 (by
      have hlt : i'.succAbove a < i'.succAbove b := Fin.succAbove_lt_succAbove_iff.mpr hab
      exact hlt)⟩

private lemma appendModes_removeOneSlot_injective {n N : ℕ} (hN : 1 ≤ N)
    (α : {α : Fin N → WaveletMode n // StrictMono α}) (i : Fin N) :
    Function.Injective (appendModes hN ![α.1 i] (removeOneSlot hN α i).1) := by
  rw [appendModes_injective_iff]
  refine ⟨Function.injective_of_subsingleton _, (removeOneSlot hN α i).2.injective,
    Set.disjoint_left.mpr ?_⟩
  rintro w ⟨j, rfl⟩ ⟨k, hk⟩
  have hk0 : k = 0 := Subsingleton.elim k 0
  subst hk0
  dsimp [removeOneSlot] at hk
  have heq := α.2.injective hk
  let eN : Fin (N - 1 + 1) ≃ Fin N := finCongr (by omega)
  have hsub : (eN.symm i).succAbove j = eN.symm i := by
    apply eN.injective
    simpa [eN] using heq.symm
  exact Fin.succAbove_ne (eN.symm i) j hsub

private lemma range_appendModes_eq_union {n M N : ℕ} (hLe : M ≤ N)
    (x : Fin M → WaveletMode n) (R : Fin (N - M) → WaveletMode n) :
    Set.range (appendModes hLe x R) = Set.range x ∪ Set.range R := by
  ext w; constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : k.val < M
    · have hk' : k = Fin.cast (Nat.add_sub_of_le hLe) (Fin.castAdd (N - M) ⟨k.val, hk⟩) := by
        ext; rfl
      rw [hk', appendModes_castAdd]; exact Or.inl ⟨_, rfl⟩
    · have hk' : k = Fin.cast (Nat.add_sub_of_le hLe) (Fin.natAdd M ⟨k.val - M, by omega⟩) := by
        ext; dsimp [Fin.cast, Fin.natAdd]; omega
      rw [hk', appendModes_natAdd]; exact Or.inr ⟨_, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.cast (Nat.add_sub_of_le hLe) (Fin.castAdd (N - M) i),
        by rw [appendModes_castAdd]⟩
    · exact ⟨Fin.cast (Nat.add_sub_of_le hLe) (Fin.natAdd M j),
        by rw [appendModes_natAdd]⟩

private lemma range_appendModes_removeOneSlot {n N : ℕ} (hN : 1 ≤ N)
    (α : {α : Fin N → WaveletMode n // StrictMono α}) (i : Fin N) :
    Set.range (appendModes hN ![α.1 i] (removeOneSlot hN α i).1) = Set.range α.1 := by
  rw [range_appendModes_eq_union]
  ext w; constructor
  · rintro (⟨k, rfl⟩ | ⟨j, rfl⟩)
    · have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0; exact ⟨i, rfl⟩
    · exact ⟨_, rfl⟩
  · rintro ⟨k, rfl⟩
    let eN : Fin (N - 1 + 1) ≃ Fin N := finCongr (by omega)
    let i' : Fin (N - 1 + 1) := eN.symm i
    let k' : Fin (N - 1 + 1) := eN.symm k
    by_cases hki : k' = i'
    · left; refine ⟨0, ?_⟩
      have : k = i := by simpa [k', i'] using congr_arg eN hki
      simp [this]
    · right; rcases Fin.exists_succAbove_eq hki with ⟨j, hj⟩
      refine ⟨j, ?_⟩
      change α.1 (eN (i'.succAbove j)) = α.1 k
      rw [hj]; simp [k', eN]

private lemma sortedTuple_removeOneSlot {n N : ℕ} (hN : 1 ≤ N)
    (α : {α : Fin N → WaveletMode n // StrictMono α}) (i : Fin N) :
    sortedTuple hN ![α.1 i] (removeOneSlot hN α i).1
      (appendModes_removeOneSlot_injective hN α i) = α := by
  apply Subtype.ext
  set hInj := appendModes_removeOneSlot_injective hN α i
  set β := sortedTuple hN ![α.1 i] (removeOneSlot hN α i).1 hInj
  set σ := ((Matrix.strictMonoProdPermEquivInjective N (WaveletMode n)).symm
    ⟨appendModes hN ![α.1 i] (removeOneSlot hN α i).1, hInj⟩).2
  have hcomp : appendModes hN ![α.1 i] (removeOneSlot hN α i).1 = β.1 ∘ σ :=
    strictMonoProdPerm_apply_symm hInj
  have hrange : Set.range β.1 = Set.range α.1 := by
    have h1 : Set.range (β.1 ∘ σ) = Set.range β.1 := by
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    rw [← h1, ← hcomp, range_appendModes_removeOneSlot]
  exact strictMono_eq_of_range_eq β.2 α.2 hrange

private lemma removeOneSlot_unique {n N : ℕ} (hN : 1 ≤ N)
    {u : WaveletMode n} {R : {R : Fin (N - 1) → WaveletMode n // StrictMono R}}
    (hInj : Function.Injective (appendModes hN ![u] R.1))
    {α : {α : Fin N → WaveletMode n // StrictMono α}}
    (hEq : sortedTuple hN ![u] R.1 hInj = α) :
    ∃ i : Fin N, α.1 i = u ∧ R = removeOneSlot hN α i := by
  set σ := ((Matrix.strictMonoProdPermEquivInjective N (WaveletMode n)).symm
    ⟨appendModes hN ![u] R.1, hInj⟩).2
  have hcomp : appendModes hN ![u] R.1 = α.1 ∘ σ := by
    rw [← hEq]; exact strictMonoProdPerm_apply_symm hInj
  have hrange_all : Set.range (![u] : Fin 1 → WaveletMode n) ∪ Set.range R.1 = Set.range α.1 := by
    rw [← range_appendModes_eq_union hN, hcomp, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  have hu_mem : u ∈ Set.range α.1 := hrange_all ▸ Or.inl ⟨0, rfl⟩
  rcases hu_mem with ⟨i, hi⟩
  refine ⟨i, hi, Subtype.ext ?_⟩
  have hdisj : Disjoint (Set.range R.1) (Set.range (![u] : Fin 1 → WaveletMode n)) :=
    ((appendModes_injective_iff hN ![u] R.1).mp hInj).2.2
  have hdisj' : Disjoint (Set.range (removeOneSlot hN α i).1)
      (Set.range (![u] : Fin 1 → WaveletMode n)) := by
    rw [← hi]; exact ((appendModes_injective_iff hN ![α.1 i] _).mp
      (appendModes_removeOneSlot_injective hN α i)).2.2
  have hrange_rem : Set.range (![u] : Fin 1 → WaveletMode n) ∪
      Set.range (removeOneSlot hN α i).1 = Set.range α.1 := by
    rw [← hi, ← range_appendModes_eq_union hN, range_appendModes_removeOneSlot]
  have hrange_eq : Set.range R.1 = Set.range (removeOneSlot hN α i).1 := by
    ext w; constructor
    · intro hw
      have hnotu : w ∉ Set.range (![u] : Fin 1 → WaveletMode n) :=
        Set.disjoint_left.mp hdisj hw
      have hmem : w ∈ Set.range α.1 := hrange_all ▸ Or.inr hw
      rcases (hrange_rem.symm ▸ hmem) with h1 | h2
      · exact absurd h1 hnotu
      · exact h2
    · intro hw
      have hnotu : w ∉ Set.range (![u] : Fin 1 → WaveletMode n) :=
        Set.disjoint_left.mp hdisj' hw
      have hmem : w ∈ Set.range α.1 := hrange_rem ▸ Or.inr hw
      rcases (hrange_all.symm ▸ hmem) with h1 | h2
      · exact absurd h1 hnotu
      · exact h2
  exact strictMono_eq_of_range_eq R.2 (removeOneSlot hN α i).2 hrange_eq

/-- **Expectation value of `O_b(w)` in terms of `ρ_b^{cumul}` (`main.tex` `Eq. 622`)**: for any
bounded test function `w` and any `N ≥ 1` state `Ψ`,
`⟨Ψ | O_b(w) | Ψ⟩ = ∑' m : ℤ, w ⟨b, m⟩ * cumulativeRDMState {b} Ψ ![⟨b, m⟩] ![⟨b, m⟩]`. -/
theorem boxObsExpectationState_eq_cumulativeRDM {n N : ℕ} (hN : 1 ≤ N) (b : Fin n)
    {w : WaveletMode n → ℂ} (hw : ∃ C : ℝ, ∀ u, ‖w u‖ ≤ C) (Ψ : SlaterSector n N) :
    boxObsExpectationState b w Ψ =
      ∑' m : ℤ, w ⟨b, m⟩ * cumulativeRDMState {b} Ψ ![⟨b, m⟩] ![⟨b, m⟩] := by
  rcases hw with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hC' : ∀ u, ‖w u‖ ≤ C' := fun u ↦ (hC u).trans (le_max_left _ _)
  have hC'0 : 0 ≤ C' := le_max_right _ _
  let F : ({α : Fin N → WaveletMode n // StrictMono α} × Fin N) → ℂ := fun p ↦
    ((‖⟪slaterBasis n N p.1, Ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) *
      (if (p.1.1 p.2).box = b then w (p.1.1 p.2) else 0)
  have hF_summable : Summable F := by
    have hnorm : Summable fun p : {α : Fin N → WaveletMode n // StrictMono α} × Fin N ↦
        ‖⟪slaterBasis n N p.1, Ψ⟫_ℂ‖ ^ 2 * C' := by
      rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg (sq_nonneg _) hC'0)]
      refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
      simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact ((summable_norm_inner_slaterBasis_sq Ψ).mul_right C').mul_left (N : ℝ)
    refine Summable.of_norm_bounded hnorm fun p ↦ ?_
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hC' _) (sq_nonneg _)
    · rw [norm_zero, mul_zero]; exact mul_nonneg (sq_nonneg _) hC'0
  have hLHS : boxObsExpectationState b w Ψ = ∑' p, F p := by
    rw [hF_summable.tsum_prod, boxObsExpectationState_def]
    refine tsum_congr fun α ↦ ?_
    rw [tsum_fintype, boxObsEig_apply, Finset.mul_sum]
  let G : (ℤ × {R : Fin (N - 1) → WaveletMode n // StrictMono R}) → ℂ := fun q ↦
    w ⟨b, q.1⟩ * rdmTerm Ψ hN ![⟨b, q.1⟩] ![⟨b, q.1⟩] q.2.1
  let sP : Set ({α : Fin N → WaveletMode n // StrictMono α} × Fin N) :=
    {p | (p.1.1 p.2).box = b}
  let ι : ↥sP → (ℤ × {R : Fin (N - 1) → WaveletMode n // StrictMono R}) :=
    fun p ↦ ((p.1.1.1 p.1.2).freq, removeOneSlot hN p.1.1 p.1.2)
  have hι_inj : Function.Injective ι := by
    rintro ⟨⟨α₁, i₁⟩, h₁⟩ ⟨⟨α₂, i₂⟩, h₂⟩ heq
    have hfreq : (α₁.1 i₁).freq = (α₂.1 i₂).freq := congr_arg Prod.fst heq
    have hrem : removeOneSlot hN α₁ i₁ = removeOneSlot hN α₂ i₂ := congr_arg Prod.snd heq
    have hmode : α₁.1 i₁ = α₂.1 i₂ := WaveletMode.ext (h₁.trans h₂.symm) hfreq
    have hα : α₁ = α₂ := by
      have hr1 := range_appendModes_removeOneSlot hN α₁ i₁
      have hr2 := range_appendModes_removeOneSlot hN α₂ i₂
      rw [hmode, hrem] at hr1
      exact Subtype.ext (strictMono_eq_of_range_eq α₁.2 α₂.2 (hr1.symm.trans hr2))
    subst hα
    have hi : i₁ = i₂ := α₁.2.injective hmode
    subst hi; rfl
  have hG_support : ∀ q, q ∉ Set.range ι → G q = 0 := by
    rintro ⟨m, R⟩ hnot
    dsimp [G]
    rw [rdmTerm_diag_eq]
    split_ifs with hInj
    · exfalso
      set α := sortedTuple hN ![⟨b, m⟩] R.1 hInj
      rcases removeOneSlot_unique hN hInj (rfl : sortedTuple hN ![⟨b, m⟩] R.1 hInj = α) with
        ⟨i, hi, hR⟩
      have hbox : (α.1 i).box = b := by rw [hi]
      apply hnot
      refine ⟨⟨(α, i), hbox⟩, ?_⟩
      exact Prod.ext (by dsimp [ι]; rw [hi]) (by dsimp [ι]; exact hR.symm)
    · rw [mul_zero]
  have hG_comp : ∀ p : ↥sP, G (ι p) = F p.1 := by
    rintro ⟨⟨α, i⟩, hbox⟩
    change (α.1 i).box = b at hbox
    have hmode : (⟨b, (α.1 i).freq⟩ : WaveletMode n) = α.1 i := WaveletMode.ext hbox.symm rfl
    dsimp [G, F, ι]
    simp only [hbox, ↓reduceIte]
    rw [hmode, rdmTerm_diag_eq, dite_eq_left (appendModes_removeOneSlot_injective hN α i),
      sortedTuple_removeOneSlot, mul_comm]
    rfl
  have hF_sub : Summable (fun p : ↥sP ↦ F p.1) := hF_summable.subtype _
  have hG_summable : Summable G := by
    rw [← Function.Injective.summable_iff hι_inj hG_support]
    exact hF_sub.congr fun p ↦ (hG_comp p).symm
  have htsum_eq : ∑' p, F p = ∑' q, G q := by
    have hsub_eq : (∑' p : ↥sP, F p.1) = ∑' p, F p := by
      refine tsum_subtype_eq_of_support_subset (s := sP) fun p hp ↦ ?_
      dsimp [F] at hp; by_contra hne; exact hp (by simp [sP] at hne; simp [hne])
    have hrange_eq : (∑' q : ↥(Set.range ι), G q.1) = ∑' q, G q :=
      tsum_subtype_eq_of_support_subset (s := Set.range ι) fun q hne ↦ by
        by_contra hnot; exact hne (hG_support q hnot)
    rw [← hsub_eq, ← hrange_eq, tsum_range G hι_inj]
    exact tsum_congr fun p ↦ (hG_comp p).symm
  rw [hLHS, htsum_eq, hG_summable.tsum_prod]
  refine tsum_congr fun m ↦ ?_
  rw [cumulativeRDMState_eq_tsum {b} Ψ hN
    (fun i ↦ by fin_cases i; simp) (fun i ↦ by fin_cases i; simp)]
  dsimp [G]
  rw [tsum_mul_left]

/-- **Time-evolved box observable via effective root density (`Eqs. 622 & 973`)**:
`⟨Ψ(t) | O_b(w) | Ψ(t)⟩ = ∑' m : ℤ, w ⟨b, m⟩ * effectiveRootDensity ... ⟨b, m⟩`. -/
theorem evolvedBoxObsExpectation_eq_effectiveRootDensity (L : ℝ) {n N : ℕ} (hL : 0 < L)
    (hn : 0 < n) (hN : 1 ≤ N) {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ) (b : Fin n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    {w : WaveletMode n → ℂ} (hw : ∃ C : ℝ, ∀ u, ‖w u‖ ≤ C) :
    boxObsExpectationState b w
        (slaterMapEquiv (dressedPsiOp L hL hn hv t) (slaterBasis n N α₀)) =
      ∑' m : ℤ, w ⟨b, m⟩ * ((effectiveRootDensity L hL hn hv t α₀ ⟨b, m⟩ : ℝ) : ℂ) := by
  rw [boxObsExpectationState_eq_cumulativeRDM hN b hw]
  refine tsum_congr fun m ↦ ?_
  rw [← cumulativeRDM_def, ← evolvedCumulativeRDM_def,
    evolvedCumulativeRDM_singleton_eq_det L hL hn hv t b α₀ hN
      (fun i ↦ by fin_cases i; rfl) (fun i ↦ by fin_cases i; rfl)]
  congr 1
  rw [effectiveRootDensity_def, Complex.ofReal_sum]
  let e : (Fin 1 → Fin N) ≃ Fin N := Equiv.funUnique (Fin 1) (Fin N)
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [cumulRDMDetTerm_def, Matrix.det_fin_one, Matrix.of_apply]
  dsimp [e]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rfl

/-! ### 2. Two-Box Product Observable `⟨O_{b₁}(w₁) O_{b₂}(w₂)⟩` (§4.4.1, Eq. 699) -/

/-- Expectation value `⟨Ψ | O_{b₁}(w₁) O_{b₂}(w₂) | Ψ⟩` in a state `Ψ ∈ SlaterSector n N`
(`Eq. 699`). -/
def twoBoxObsExpectationState {n N : ℕ} (b₁ b₂ : Fin n) (w₁ w₂ : WaveletMode n → ℂ)
    (Ψ : SlaterSector n N) : ℂ :=
  ∑' α : {α : Fin N → WaveletMode n // StrictMono α},
    ((‖⟪slaterBasis n N α, Ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * (boxObsEig b₁ w₁ α * boxObsEig b₂ w₂ α)

theorem twoBoxObsExpectationState_def {n N : ℕ} (b₁ b₂ : Fin n) (w₁ w₂ : WaveletMode n → ℂ)
    (Ψ : SlaterSector n N) :
    twoBoxObsExpectationState b₁ b₂ w₁ w₂ Ψ =
      ∑' α : {α : Fin N → WaveletMode n // StrictMono α},
        ((‖⟪slaterBasis n N α, Ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * (boxObsEig b₁ w₁ α * boxObsEig b₂ w₂ α) := by
  rfl

private def removeTwoSlots {n N : ℕ} (hN : 2 ≤ N)
    (α : {α : Fin N → WaveletMode n // StrictMono α}) (i₁ i₂ : Fin N) (hne : i₁ ≠ i₂) :
    {R : Fin (N - 2) → WaveletMode n // StrictMono R} :=
  let s : Finset (Fin N) := (Finset.univ.erase i₁).erase i₂
  have hcard : s.card = N - 2 := by
    have hmem2 : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem (Finset.mem_univ i₁),
      Finset.card_univ, Fintype.card_fin]
    omega
  let e : Fin (N - 2) ≃o s := s.orderIsoOfFin hcard
  ⟨fun j ↦ α.1 (e j).1, fun a b hab ↦ α.2 (e.strictMono hab)⟩

private lemma range_removeTwoSlots {n N : ℕ} (hN : 2 ≤ N)
    (α : {α : Fin N → WaveletMode n // StrictMono α}) (i₁ i₂ : Fin N) (hne : i₁ ≠ i₂) :
    Set.range (removeTwoSlots hN α i₁ i₂ hne).1 = Set.range α.1 \ {α.1 i₁, α.1 i₂} := by
  let s : Finset (Fin N) := (Finset.univ.erase i₁).erase i₂
  have hcard : s.card = N - 2 := by
    have hmem2 : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem (Finset.mem_univ i₁),
      Finset.card_univ, Fintype.card_fin]
    omega
  let e : Fin (N - 2) ≃o s := s.orderIsoOfFin hcard
  ext w; constructor
  · rintro ⟨j, rfl⟩
    refine ⟨⟨(e j).1, rfl⟩, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    have hk := (e j).2
    simp only [s, Finset.mem_erase, Finset.mem_univ, and_true] at hk
    exact ⟨fun h ↦ hk.2 (α.2.injective h), fun h ↦ hk.1 (α.2.injective h)⟩
  · rintro ⟨⟨k, rfl⟩, hnot⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    have hk : k ∈ s := by
      simp only [s, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ hnot.2 (by rw [h]), fun h ↦ hnot.1 (by rw [h])⟩
    refine ⟨e.symm ⟨k, hk⟩, ?_⟩
    change α.1 (e (e.symm ⟨k, hk⟩)).1 = α.1 k
    simp

private lemma appendModes_removeTwoSlots_injective {n N : ℕ} (hN : 2 ≤ N)
    (α : {α : Fin N → WaveletMode n // StrictMono α}) (i₁ i₂ : Fin N) (hne : i₁ ≠ i₂) :
    Function.Injective (appendModes hN ![α.1 i₁, α.1 i₂] (removeTwoSlots hN α i₁ i₂ hne).1) := by
  rw [appendModes_injective_iff]
  refine ⟨fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [α.2.injective.eq_iff],
    (removeTwoSlots hN α i₁ i₂ hne).2.injective, Set.disjoint_left.mpr ?_⟩
  rintro w hwR ⟨k, rfl⟩
  rw [range_removeTwoSlots] at hwR
  fin_cases k <;> simp at hwR

private lemma range_appendModes_removeTwoSlots {n N : ℕ} (hN : 2 ≤ N)
    (α : {α : Fin N → WaveletMode n // StrictMono α}) (i₁ i₂ : Fin N) (hne : i₁ ≠ i₂) :
    Set.range (appendModes hN ![α.1 i₁, α.1 i₂] (removeTwoSlots hN α i₁ i₂ hne).1) =
      Set.range α.1 := by
  rw [range_appendModes_eq_union, range_removeTwoSlots]
  have hpair : Set.range (![α.1 i₁, α.1 i₂] : Fin 2 → WaveletMode n) = {α.1 i₁, α.1 i₂} := by
    ext w; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [hpair]
  exact Set.union_sdiff_cancel (fun w hw ↦ by
    rcases hw with rfl | rfl
    · exact ⟨i₁, rfl⟩
    · exact ⟨i₂, rfl⟩)

private lemma sortedTuple_removeTwoSlots {n N : ℕ} (hN : 2 ≤ N)
    (α : {α : Fin N → WaveletMode n // StrictMono α}) (i₁ i₂ : Fin N) (hne : i₁ ≠ i₂) :
    sortedTuple hN ![α.1 i₁, α.1 i₂] (removeTwoSlots hN α i₁ i₂ hne).1
      (appendModes_removeTwoSlots_injective hN α i₁ i₂ hne) = α := by
  apply Subtype.ext
  set hInj := appendModes_removeTwoSlots_injective hN α i₁ i₂ hne
  set β := sortedTuple hN ![α.1 i₁, α.1 i₂] (removeTwoSlots hN α i₁ i₂ hne).1 hInj
  set σ := ((Matrix.strictMonoProdPermEquivInjective N (WaveletMode n)).symm
    ⟨appendModes hN ![α.1 i₁, α.1 i₂] (removeTwoSlots hN α i₁ i₂ hne).1, hInj⟩).2
  have hcomp : appendModes hN ![α.1 i₁, α.1 i₂] (removeTwoSlots hN α i₁ i₂ hne).1 = β.1 ∘ σ :=
    strictMonoProdPerm_apply_symm hInj
  have hrange : Set.range β.1 = Set.range α.1 := by
    have h1 : Set.range (β.1 ∘ σ) = Set.range β.1 := by
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    rw [← h1, ← hcomp, range_appendModes_removeTwoSlots]
  exact strictMono_eq_of_range_eq β.2 α.2 hrange

/-- **Two-box observable expectation value via `ρ_{b₁, b₂}^{cumul}` (`main.tex` `Eq. 699`)**:
for distinct boxes `b₁ ≠ b₂`, `N ≥ 2`, and bounded test functions `w₁, w₂`,
`⟨Ψ | O_{b₁}(w₁) O_{b₂}(w₂) | Ψ⟩ = ∑' p : ℤ × ℤ, w₁ ⟨b₁, p.1⟩ w₂ ⟨b₂, p.2⟩ ρ_{b₁,b₂}^{cumul}`. -/
theorem twoBoxObsExpectationState_eq_cumulativeRDM {n N : ℕ} (hN : 2 ≤ N)
    {b₁ b₂ : Fin n} (hb : b₁ ≠ b₂)
    {w₁ w₂ : WaveletMode n → ℂ} (hw₁ : ∃ C₁ : ℝ, ∀ u, ‖w₁ u‖ ≤ C₁)
    (hw₂ : ∃ C₂ : ℝ, ∀ u, ‖w₂ u‖ ≤ C₂) (Ψ : SlaterSector n N) :
    twoBoxObsExpectationState b₁ b₂ w₁ w₂ Ψ =
      ∑' p : ℤ × ℤ, w₁ ⟨b₁, p.1⟩ * w₂ ⟨b₂, p.2⟩ *
        cumulativeRDMState {b₁, b₂} Ψ ![⟨b₁, p.1⟩, ⟨b₂, p.2⟩] ![⟨b₁, p.1⟩, ⟨b₂, p.2⟩] := by
  rcases hw₁ with ⟨C₁, hC₁⟩; rcases hw₂ with ⟨C₂, hC₂⟩
  let C₁' := max C₁ 0; let C₂' := max C₂ 0
  have hC₁' : ∀ u, ‖w₁ u‖ ≤ C₁' := fun u ↦ (hC₁ u).trans (le_max_left _ _)
  have hC₂' : ∀ u, ‖w₂ u‖ ≤ C₂' := fun u ↦ (hC₂ u).trans (le_max_left _ _)
  have hC0 : 0 ≤ C₁' * C₂' := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  let F : ({α : Fin N → WaveletMode n // StrictMono α} × (Fin N × Fin N)) → ℂ := fun p ↦
    ((‖⟪slaterBasis n N p.1, Ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) *
      ((if (p.1.1 p.2.1).box = b₁ then w₁ (p.1.1 p.2.1) else 0) *
        (if (p.1.1 p.2.2).box = b₂ then w₂ (p.1.1 p.2.2) else 0))
  have hF_summable : Summable F := by
    have hnorm : Summable fun p : {α : Fin N → WaveletMode n // StrictMono α} × (Fin N × Fin N) ↦
        ‖⟪slaterBasis n N p.1, Ψ⟫_ℂ‖ ^ 2 * (C₁' * C₂') := by
      rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg (sq_nonneg _) hC0)]
      refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
      simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul]
      exact ((summable_norm_inner_slaterBasis_sq Ψ).mul_right (C₁' * C₂')).mul_left
        ((N * N : ℕ) : ℝ)
    refine Summable.of_norm_bounded hnorm fun p ↦ ?_
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _) (le_max_right _ _))
      (sq_nonneg _)
    · split_ifs
      · exact hC₁' _
      · rw [norm_zero]; exact le_max_right _ _
    · split_ifs
      · exact hC₂' _
      · rw [norm_zero]; exact le_max_right _ _
  have hLHS : twoBoxObsExpectationState b₁ b₂ w₁ w₂ Ψ = ∑' p, F p := by
    rw [hF_summable.tsum_prod, twoBoxObsExpectationState_def]
    refine tsum_congr fun α ↦ ?_
    rw [tsum_fintype, boxObsEig_apply, boxObsEig_apply, Fintype.sum_prod_type, Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]
  let G : ((ℤ × ℤ) × {R : Fin (N - 2) → WaveletMode n // StrictMono R}) → ℂ := fun q ↦
    (w₁ ⟨b₁, q.1.1⟩ * w₂ ⟨b₂, q.1.2⟩) *
      rdmTerm Ψ hN ![⟨b₁, q.1.1⟩, ⟨b₂, q.1.2⟩] ![⟨b₁, q.1.1⟩, ⟨b₂, q.1.2⟩] q.2.1
  let sP : Set ({α : Fin N → WaveletMode n // StrictMono α} × (Fin N × Fin N)) :=
    {p | (p.1.1 p.2.1).box = b₁ ∧ (p.1.1 p.2.2).box = b₂}
  let ι : ↥sP → ((ℤ × ℤ) × {R : Fin (N - 2) → WaveletMode n // StrictMono R}) :=
    fun p ↦ (((p.1.1.1 p.1.2.1).freq, (p.1.1.1 p.1.2.2).freq),
      removeTwoSlots hN p.1.1 p.1.2.1 p.1.2.2
        (fun h ↦ hb (by rw [← p.2.1, h, p.2.2])))
  have hι_inj : Function.Injective ι := by
    rintro ⟨⟨α₁, i₁, j₁⟩, hb11, hb12⟩ ⟨⟨α₂, i₂, j₂⟩, hb21, hb22⟩ heq
    have hm1 : α₁.1 i₁ = α₂.1 i₂ :=
      WaveletMode.ext (hb11.trans hb21.symm) (congr_arg (fun x ↦ x.1.1) heq)
    have hm2 : α₁.1 j₁ = α₂.1 j₂ :=
      WaveletMode.ext (hb12.trans hb22.symm) (congr_arg (fun x ↦ x.1.2) heq)
    have hrem : removeTwoSlots hN α₁ i₁ j₁ (fun h ↦ hb (by rw [← hb11, h, hb12])) =
        removeTwoSlots hN α₂ i₂ j₂ (fun h ↦ hb (by rw [← hb21, h, hb22])) :=
      congr_arg Prod.snd heq
    have hα : α₁ = α₂ := by
      have hr1 := range_appendModes_removeTwoSlots hN α₁ i₁ j₁
        (fun h ↦ hb (by rw [← hb11, h, hb12]))
      have hr2 := range_appendModes_removeTwoSlots hN α₂ i₂ j₂
        (fun h ↦ hb (by rw [← hb21, h, hb22]))
      have hpair : (![α₁.1 i₁, α₁.1 j₁] : Fin 2 → WaveletMode n) = ![α₂.1 i₂, α₂.1 j₂] := by
        rw [hm1, hm2]
      have hrem1 : (removeTwoSlots hN α₁ i₁ j₁ (fun h ↦ hb (by rw [← hb11, h, hb12]))).1 =
          (removeTwoSlots hN α₂ i₂ j₂ (fun h ↦ hb (by rw [← hb21, h, hb22]))).1 :=
        congr_arg Subtype.val hrem
      rw [hpair, hrem1] at hr1
      exact Subtype.ext (strictMono_eq_of_range_eq α₁.2 α₂.2 (hr1.symm.trans hr2))
    subst hα
    have hi : i₁ = i₂ := α₁.2.injective hm1
    have hj : j₁ = j₂ := α₁.2.injective hm2
    subst hi; subst hj; rfl
  have hG_support : ∀ q, q ∉ Set.range ι → G q = 0 := by
    rintro ⟨⟨m₁, m₂⟩, R⟩ hnot
    dsimp [G]
    rw [rdmTerm_diag_eq]
    split_ifs with hInj
    · exfalso
      set α := sortedTuple hN ![⟨b₁, m₁⟩, ⟨b₂, m₂⟩] R.1 hInj
      set σ := ((Matrix.strictMonoProdPermEquivInjective N (WaveletMode n)).symm
        ⟨appendModes hN ![⟨b₁, m₁⟩, ⟨b₂, m₂⟩] R.1, hInj⟩).2
      have hcomp : appendModes hN ![⟨b₁, m₁⟩, ⟨b₂, m₂⟩] R.1 = α.1 ∘ σ :=
        strictMonoProdPerm_apply_symm hInj
      have hall : Set.range (![⟨b₁, m₁⟩, ⟨b₂, m₂⟩] : Fin 2 → WaveletMode n) ∪ Set.range R.1 =
          Set.range α.1 := by
        rw [← range_appendModes_eq_union hN, hcomp, Set.range_comp, Equiv.range_eq_univ,
          Set.image_univ]
      have hm1 : (⟨b₁, m₁⟩ : WaveletMode n) ∈ Set.range α.1 := hall ▸ Or.inl ⟨0, rfl⟩
      have hm2 : (⟨b₂, m₂⟩ : WaveletMode n) ∈ Set.range α.1 := hall ▸ Or.inl ⟨1, rfl⟩
      rcases hm1 with ⟨i₁, hi₁⟩; rcases hm2 with ⟨i₂, hi₂⟩
      have hne : i₁ ≠ i₂ := fun h ↦ hb (by
        have h1 : (α.1 i₁).box = b₁ := by rw [hi₁]
        have h2 : (α.1 i₂).box = b₂ := by rw [hi₂]
        rw [← h1, h, h2])
      have hR_eq : R = removeTwoSlots hN α i₁ i₂ hne := by
        apply Subtype.ext
        have hdisj : Disjoint (Set.range R.1)
            (Set.range (![⟨b₁, m₁⟩, ⟨b₂, m₂⟩] : Fin 2 → WaveletMode n)) :=
          ((appendModes_injective_iff hN _ R.1).mp hInj).2.2
        have hpair : Set.range (![⟨b₁, m₁⟩, ⟨b₂, m₂⟩] : Fin 2 → WaveletMode n) =
            {α.1 i₁, α.1 i₂} := by
          ext w; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, hi₁, hi₂]
          constructor
          · rintro ⟨k, rfl⟩; fin_cases k <;> simp
          · rintro (rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
        have hrange : Set.range R.1 = Set.range (removeTwoSlots hN α i₁ i₂ hne).1 := by
          rw [range_removeTwoSlots]
          ext w; constructor
          · intro hw
            exact ⟨hall ▸ Or.inr hw, by rw [← hpair]; exact Set.disjoint_left.mp hdisj hw⟩
          · rintro ⟨hwα, hnotp⟩
            rcases (hall.symm ▸ hwα) with h1 | h2
            · exact absurd (hpair ▸ h1) hnotp
            · exact h2
        exact strictMono_eq_of_range_eq R.2 (removeTwoSlots hN α i₁ i₂ hne).2 hrange
      apply hnot
      refine ⟨⟨(α, (i₁, i₂)), ⟨by rw [hi₁], by rw [hi₂]⟩⟩, ?_⟩
      exact Prod.ext (Prod.ext (by dsimp [ι]; rw [hi₁]) (by dsimp [ι]; rw [hi₂]))
        (by dsimp [ι]; exact hR_eq.symm)
    · rw [mul_zero]
  have hG_comp : ∀ p : ↥sP, G (ι p) = F p.1 := by
    rintro ⟨⟨α, i₁, i₂⟩, hb1, hb2⟩
    dsimp only at hb1 hb2
    have hm1 : (⟨b₁, (α.1 i₁).freq⟩ : WaveletMode n) = α.1 i₁ := WaveletMode.ext hb1.symm rfl
    have hm2 : (⟨b₂, (α.1 i₂).freq⟩ : WaveletMode n) = α.1 i₂ := WaveletMode.ext hb2.symm rfl
    dsimp [G, F, ι]
    simp only [hb1, hb2, ↓reduceIte]
    rw [hm1, hm2, rdmTerm_diag_eq,
      dite_eq_left (appendModes_removeTwoSlots_injective hN α i₁ i₂ _),
      sortedTuple_removeTwoSlots, mul_comm]; rfl
  have hF_sub : Summable (fun p : ↥sP ↦ F p.1) := hF_summable.subtype _
  have hG_summable : Summable G := by
    rw [← Function.Injective.summable_iff hι_inj hG_support]
    exact hF_sub.congr fun p ↦ (hG_comp p).symm
  have htsum_eq : ∑' p, F p = ∑' q, G q := by
    have hsub_eq : (∑' p : ↥sP, F p.1) = ∑' p, F p := by
      refine tsum_subtype_eq_of_support_subset (s := sP) fun p hp ↦ ?_
      dsimp [F] at hp
      by_contra hnot
      have h0 : (if (p.1.1 p.2.1).box = b₁ then w₁ (p.1.1 p.2.1) else 0) *
          (if (p.1.1 p.2.2).box = b₂ then w₂ (p.1.1 p.2.2) else 0) = 0 := by
        by_cases h1 : (p.1.1 p.2.1).box = b₁
        · have h2 : (p.1.1 p.2.2).box ≠ b₂ := fun h2 ↦ hnot ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
      exact hp (by dsimp only; rw [h0, mul_zero])
    have hrange_eq : (∑' q : ↥(Set.range ι), G q.1) = ∑' q, G q :=
      tsum_subtype_eq_of_support_subset (s := Set.range ι) fun q hne ↦ by
        by_contra hnot; exact hne (hG_support q hnot)
    rw [← hsub_eq, ← hrange_eq, tsum_range G hι_inj]
    exact tsum_congr fun p ↦ (hG_comp p).symm
  rw [hLHS, htsum_eq, hG_summable.tsum_prod]
  refine tsum_congr fun p ↦ ?_
  rw [cumulativeRDMState_eq_tsum {b₁, b₂} Ψ hN
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)]
  dsimp [G]
  rw [tsum_mul_left]

/-- **Time-evolved two-box observable via Theorem 2 (`Eq. 699` + `L701`)**. -/
theorem evolvedTwoBoxObsExpectation_eq_det (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n)
    (hN : 2 ≤ N) {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ)
    {b₁ b₂ : Fin n} (hb : b₁ ≠ b₂)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    {w₁ w₂ : WaveletMode n → ℂ} (hw₁ : ∃ C₁ : ℝ, ∀ u, ‖w₁ u‖ ≤ C₁)
    (hw₂ : ∃ C₂ : ℝ, ∀ u, ‖w₂ u‖ ≤ C₂) :
    twoBoxObsExpectationState b₁ b₂ w₁ w₂
        (slaterMapEquiv (dressedPsiOp L hL hn hv t) (slaterBasis n N α₀)) =
      ∑' p : ℤ × ℤ, w₁ ⟨b₁, p.1⟩ * w₂ ⟨b₂, p.2⟩ *
        ∑ q : Fin 2 → Fin N,
          cumulRDMDetTerm L hL hn hv t α₀ ![⟨b₁, p.1⟩, ⟨b₂, p.2⟩] ![⟨b₁, p.1⟩, ⟨b₂, p.2⟩] q := by
  rw [twoBoxObsExpectationState_eq_cumulativeRDM hN hb hw₁ hw₂]
  refine tsum_congr fun p ↦ ?_
  congr 1
  rw [← cumulativeRDM_def, ← evolvedCumulativeRDM_def]
  exact evolvedCumulativeRDM_pair_eq_det L hL hn hv t b₁ b₂ α₀ hN
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)

/-! ### 3. Boson Density Two-Point Function (§4.2 Eqs. 607, 611 & §5.4.2 Eqs. 978, 988, 998) -/

/-- Repaired single-box one-point density `⟨φ†(x) φ(x)⟩` with the exact wavelet-box normalization
`n / L` (each box mode on `boxIoo L b` has amplitude `√(n / L)`). -/
def onePointDensity (L : ℝ) {n N : ℕ} (b : Fin n) (x : ℝ) (Ψ : SlaterSector n N) : ℂ :=
  ((n : ℝ) / L : ℂ) * ∑' p : ℤ × ℤ,
    Complex.exp (Complex.I * (x : ℂ) *
      (((boxMomentum L n p.2 - boxMomentum L n p.1 : ℝ) : ℂ))) *
      cumulativeRDMState {b} Ψ ![⟨b, p.1⟩] ![⟨b, p.2⟩]

theorem onePointDensity_def (L : ℝ) {n N : ℕ} (b : Fin n) (x : ℝ) (Ψ : SlaterSector n N) :
    onePointDensity L b x Ψ =
      ((n : ℝ) / L : ℂ) * ∑' p : ℤ × ℤ,
        Complex.exp (Complex.I * (x : ℂ) *
          (((boxMomentum L n p.2 - boxMomentum L n p.1 : ℝ) : ℂ))) *
          cumulativeRDMState {b} Ψ ![⟨b, p.1⟩] ![⟨b, p.2⟩] := by rfl

/-- Repaired single-box density two-point function `⟨:φ†(x)φ(x)φ†(y)φ(y):⟩` (`Eq. 611` repaired
with the true `(n / L)^2` wavelet-box prefactor in place of `1 / L^2`). -/
def twoPointDensity (L : ℝ) {n N : ℕ} (b : Fin n) (x y : ℝ) (Ψ : SlaterSector n N) : ℂ :=
  (((n : ℝ) / L) ^ 2 : ℂ) * ∑' p : (ℤ × ℤ) × (ℤ × ℤ),
    Complex.exp (Complex.I * (x : ℂ) *
        (((boxMomentum L n p.2.1 - boxMomentum L n p.1.1 : ℝ) : ℂ)) +
      Complex.I * (y : ℂ) *
        (((boxMomentum L n p.2.2 - boxMomentum L n p.1.2 : ℝ) : ℂ))) *
      cumulativeRDMState {b} Ψ ![⟨b, p.1.1⟩, ⟨b, p.1.2⟩] ![⟨b, p.2.1⟩, ⟨b, p.2.2⟩]

theorem twoPointDensity_def (L : ℝ) {n N : ℕ} (b : Fin n) (x y : ℝ) (Ψ : SlaterSector n N) :
    twoPointDensity L b x y Ψ =
      (((n : ℝ) / L) ^ 2 : ℂ) * ∑' p : (ℤ × ℤ) × (ℤ × ℤ),
        Complex.exp (Complex.I * (x : ℂ) *
            (((boxMomentum L n p.2.1 - boxMomentum L n p.1.1 : ℝ) : ℂ)) +
          Complex.I * (y : ℂ) *
            (((boxMomentum L n p.2.2 - boxMomentum L n p.1.2 : ℝ) : ℂ))) *
          cumulativeRDMState {b} Ψ ![⟨b, p.1.1⟩, ⟨b, p.1.2⟩] ![⟨b, p.2.1⟩, ⟨b, p.2.2⟩] := by rfl

private lemma tsum_empty_strictMono {n : ℕ} (f : {R : Fin 0 → WaveletMode n // StrictMono R} → ℂ) :
    (∑' R, f R) = f ⟨Fin.elim0, fun i ↦ i.elim0⟩ :=
  tsum_eq_single ⟨Fin.elim0, fun i ↦ i.elim0⟩ fun _R hR ↦
    absurd (Subtype.ext (funext fun i ↦ i.elim0)) hR

/-- Physical normalization check: a single-particle wavelet eigenstate `|⟨b, k⟩⟩` has uniform
density `n / L` on box `b`, integrating to `1` over `boxIoo L b` (confirming `n / L` rather than
`1 / L`). -/
theorem onePointDensity_singleParticle {L : ℝ} {n : ℕ} (b : Fin n) (k : ℤ) (x : ℝ) :
    let α : {α : Fin 1 → WaveletMode n // StrictMono α} := ⟨![⟨b, k⟩], fun i j h ↦ by omega⟩
    onePointDensity L b x (slaterBasis n 1 α) = ((n : ℝ) / L : ℂ) := by
  intro α
  rw [onePointDensity_def, tsum_eq_single (k, k)]
  · rw [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      cumulativeRDMState_eq_tsum {b} (slaterBasis n 1 α) (le_refl 1)
        (fun i ↦ by fin_cases i; simp) (fun i ↦ by fin_cases i; simp),
      tsum_empty_strictMono, rdmTerm_def]
    have heq : appendModes (le_refl 1) ![⟨b, k⟩] Fin.elim0 = α.1 := by
      funext i; fin_cases i
      have h0 : (0 : Fin 1) =
          Fin.cast (Nat.add_sub_of_le (le_refl 1)) (Fin.castAdd (1 - 1) 0) := rfl
      exact (congr_arg (appendModes (le_refl 1) ![⟨b, k⟩] Fin.elim0) h0).trans
        (appendModes_castAdd (le_refl 1) ![⟨b, k⟩] Fin.elim0 0)
    rw [heq, slaterModeVec_strictMono, orthonormal_iff_ite.mp (slaterBasis n 1).orthonormal]
    simp
  · rintro ⟨h, p⟩ hne
    rw [cumulativeRDMState_eq_tsum {b} (slaterBasis n 1 α) (le_refl 1)
      (fun i ↦ by fin_cases i; simp) (fun i ↦ by fin_cases i; simp),
      tsum_empty_strictMono, rdmTerm_def]
    have h1 : appendModes (le_refl 1) ![⟨b, h⟩] Fin.elim0 =
        (⟨![⟨b, h⟩], fun i j hij ↦ by omega⟩ :
          {α : Fin 1 → WaveletMode n // StrictMono α}).1 := by
      funext i; fin_cases i
      have h0 : (0 : Fin 1) =
          Fin.cast (Nat.add_sub_of_le (le_refl 1)) (Fin.castAdd (1 - 1) 0) := rfl
      exact (congr_arg (appendModes (le_refl 1) ![⟨b, h⟩] Fin.elim0) h0).trans
        (appendModes_castAdd (le_refl 1) ![⟨b, h⟩] Fin.elim0 0)
    have h2 : appendModes (le_refl 1) ![⟨b, p⟩] Fin.elim0 =
        (⟨![⟨b, p⟩], fun i j hij ↦ by omega⟩ :
          {α : Fin 1 → WaveletMode n // StrictMono α}).1 := by
      funext i; fin_cases i
      have h0 : (0 : Fin 1) =
          Fin.cast (Nat.add_sub_of_le (le_refl 1)) (Fin.castAdd (1 - 1) 0) := rfl
      exact (congr_arg (appendModes (le_refl 1) ![⟨b, p⟩] Fin.elim0) h0).trans
        (appendModes_castAdd (le_refl 1) ![⟨b, p⟩] Fin.elim0 0)
    rw [h1, h2, slaterModeVec_strictMono, slaterModeVec_strictMono,
      orthonormal_iff_ite.mp (slaterBasis n 1).orthonormal,
      orthonormal_iff_ite.mp (slaterBasis n 1).orthonormal]
    by_cases hhk : h = k
    · have hpk : p ≠ k := fun hp ↦ hne (Prod.ext hhk hp)
      have hne_p : (⟨![⟨b, p⟩], fun i j hij ↦ by omega⟩ :
          {α : Fin 1 → WaveletMode n // StrictMono α}) ≠ α := fun heq ↦
        hpk (by have := congr_arg (fun a : {α : Fin 1 → WaveletMode n // StrictMono α} ↦
          (a.1 0).freq) heq; exact this)
      simp [hne_p]
    · have hne_h : (⟨![⟨b, h⟩], fun i j hij ↦ by omega⟩ :
          {α : Fin 1 → WaveletMode n // StrictMono α}) ≠ α := fun heq ↦
        hhk (by have := congr_arg (fun a : {α : Fin 1 → WaveletMode n // StrictMono α} ↦
          (a.1 0).freq) heq; exact this)
      simp [hne_h]

private lemma appendModes_two_zero {n : ℕ} (x : Fin 2 → WaveletMode n) :
    appendModes (le_refl 2) x Fin.elim0 = x := by
  funext i
  have hi : i = Fin.cast (Nat.add_sub_of_le (le_refl 2)) (Fin.castAdd (2 - 2) i) := by ext; rfl
  exact (congr_arg (appendModes (le_refl 2) x Fin.elim0) hi).trans
    (appendModes_castAdd (le_refl 2) x Fin.elim0 i)

private lemma prod_boxParticleCount_two_same {n : ℕ} (b : Fin n) (k₁ k₂ : ℤ) :
    ∏ c : Fin n,
        ((boxParticleCount (![⟨b, k₁⟩, ⟨b, k₂⟩] : Fin 2 → WaveletMode n) c).factorial : ℝ) =
      2 := by
  rw [Finset.prod_eq_single b]
  · have hcnt : boxParticleCount (![⟨b, k₁⟩, ⟨b, k₂⟩] : Fin 2 → WaveletMode n) b = 2 := by
      rw [boxParticleCount_def]
      have hfilt : Finset.univ.filter (fun j : Fin 2 ↦
          ((![⟨b, k₁⟩, ⟨b, k₂⟩] : Fin 2 → WaveletMode n) j).box = b) = Finset.univ := by
        ext j; fin_cases j <;> simp
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
    rw [hcnt]; norm_num
  · intro c _ hcb
    have hcnt : boxParticleCount (![⟨b, k₁⟩, ⟨b, k₂⟩] : Fin 2 → WaveletMode n) c = 0 := by
      rw [boxParticleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; fin_cases j <;> simp [hcb.symm]
    rw [hcnt]; norm_num
  · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma perm_fin2_univ :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap (0 : Fin 2) 1} := by
  ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h0 : σ 0 = 0
  · left; ext i; fin_cases i
    · simpa using congr_arg Fin.val h0
    · have h1 := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
      have h0v : (σ 0).val = 0 := congr_arg Fin.val h0
      have hv1 : (σ 1).val ≠ 0 := by rw [← h0v]; exact fun h ↦ h1 (Fin.ext h)
      have hlt := (σ 1).isLt
      change (σ 1).val = 1
      omega
  · right; ext i; fin_cases i
    · have hv0 : (σ 0).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
      have hlt := (σ 0).isLt
      change (σ 0).val = 1
      omega
    · have hv0 : (σ 0).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
      have h1 := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
      have hv1 : (σ 1).val ≠ (σ 0).val := fun h ↦ h1 (Fin.ext h)
      have hlt0 := (σ 0).isLt; have hlt1 := (σ 1).isLt
      change (σ 1).val = 0
      omega

/-- Exact two-particle wavefunction match (`Eq. 607 ↔ Eq. 611` repaired): for `N = 2` particles in
box `b` with `k₁ < k₂` and `x, y ∈ boxIoo L b` (`x ≠ y`), `twoPointDensity L b x y |⟨b,k₁⟩,⟨b,k₂⟩⟩`
equals `4 * ‖waveletStateWave L ![⟨b, k₁⟩, ⟨b, k₂⟩] ![x, y]‖ ^ 2` (matching `|⟨0|φ(x)φ(y)|χ⟩|^2`
under the `bosonInner` normalization `‖χ‖_{L²}^2 = 1 / 2!`). -/
theorem twoPointDensity_twoParticle_eq_wavefunction_normSq {L : ℝ} (hL : 0 < L) {n : ℕ}
    (hn : 0 < n) (b : Fin n) {k₁ k₂ : ℤ} (hk : k₁ < k₂) {x y : ℝ}
    (hx : x ∈ boxIoo L b) (hy : y ∈ boxIoo L b) (hxy : x ≠ y) :
    let α : {α : Fin 2 → WaveletMode n // StrictMono α} :=
      ⟨![⟨b, k₁⟩, ⟨b, k₂⟩], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd hij (by decide)
                | exact (WaveletMode.lt_iff _ _).mpr (Or.inr ⟨rfl, hk⟩)⟩
    twoPointDensity L b x y (slaterBasis n 2 α) =
      ((4 * ‖waveletStateWave L α.1 ![x, y]‖ ^ 2 : ℝ) : ℂ) := by
  intro α
  have hcumul_eval (h₁ h₂ p₁ p₂ : ℤ) :
      cumulativeRDMState {b} (slaterBasis n 2 α) ![⟨b, h₁⟩, ⟨b, h₂⟩] ![⟨b, p₁⟩, ⟨b, p₂⟩] =
        (if h₁ = k₁ ∧ h₂ = k₂ then (1 : ℂ) else if h₁ = k₂ ∧ h₂ = k₁ then -1 else 0) *
        (if p₁ = k₁ ∧ p₂ = k₂ then (1 : ℂ) else if p₁ = k₂ ∧ p₂ = k₁ then -1 else 0) := by
    rw [cumulativeRDMState_eq_tsum {b} (slaterBasis n 2 α) (le_refl 2)
      (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp),
      tsum_empty_strictMono, rdmTerm_def, appendModes_two_zero, appendModes_two_zero]
    have hinner_pair (a₁ a₂ : ℤ) :
        ⟪slaterModeVec (![⟨b, a₁⟩, ⟨b, a₂⟩] : Fin 2 → WaveletMode n), slaterBasis n 2 α⟫_ℂ =
        if a₁ = k₁ ∧ a₂ = k₂ then 1 else if a₁ = k₂ ∧ a₂ = k₁ then -1 else 0 := by
      split_ifs with h1 h2
      · rw [h1.1, h1.2]
        have : (![⟨b, k₁⟩, ⟨b, k₂⟩] : Fin 2 → WaveletMode n) = α.1 := rfl
        rw [this, slaterModeVec_strictMono, orthonormal_iff_ite.mp (slaterBasis n 2).orthonormal]
        simp
      · rw [h2.1, h2.2]
        have : (![⟨b, k₂⟩, ⟨b, k₁⟩] : Fin 2 → WaveletMode n) =
            α.1 ∘ Equiv.swap (0 : Fin 2) 1 := by
          funext i; fin_cases i <;> simp [α]
        rw [slaterModeVec_of_injective α (Equiv.swap 0 1) this, inner_smul_left,
          Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
          orthonormal_iff_ite.mp (slaterBasis n 2).orthonormal]
        simp
      · by_cases hInj : Function.Injective (![⟨b, a₁⟩, ⟨b, a₂⟩] : Fin 2 → WaveletMode n)
        · set β := ((Matrix.strictMonoProdPermEquivInjective 2 (WaveletMode n)).symm
            ⟨![⟨b, a₁⟩, ⟨b, a₂⟩], hInj⟩).1
          set σ := ((Matrix.strictMonoProdPermEquivInjective 2 (WaveletMode n)).symm
            ⟨![⟨b, a₁⟩, ⟨b, a₂⟩], hInj⟩).2
          have hcomp : (![⟨b, a₁⟩, ⟨b, a₂⟩] : Fin 2 → WaveletMode n) = β.1 ∘ σ :=
            strictMonoProdPerm_apply_symm hInj
          rw [slaterModeVec_of_injective β σ hcomp, inner_smul_left,
            orthonormal_iff_ite.mp (slaterBasis n 2).orthonormal]
          have hne : β ≠ α := by
            intro hβα
            rw [hβα] at hcomp
            have h0 := congr_fun hcomp 0
            have h1' := congr_fun hcomp 1
            dsimp only [Function.comp_apply] at h0 h1'
            have hσ : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
            have hcases : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
              have h0' := (σ 0).isLt; have h1'' := (σ 1).isLt; omega
            rcases hcases with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩
            · rw [hs0] at h0; rw [hs1] at h1'
              exact h1 ⟨congr_arg WaveletMode.freq h0, congr_arg WaveletMode.freq h1'⟩
            · rw [hs0] at h0; rw [hs1] at h1'
              exact h2 ⟨congr_arg WaveletMode.freq h0, congr_arg WaveletMode.freq h1'⟩
          simp [hne]
        · rw [slaterModeVec_eq_zero_of_not_injective hInj, inner_zero_left]
    rw [hinner_pair h₁ h₂, hinner_pair p₁ p₂]
    split_ifs <;> simp
  let S : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    {((k₁, k₂), (k₁, k₂)), ((k₁, k₂), (k₂, k₁)), ((k₂, k₁), (k₁, k₂)), ((k₂, k₁), (k₂, k₁))}
  rw [twoPointDensity_def, tsum_eq_sum (s := S)]
  swap
  · rintro ⟨⟨h₁, h₂⟩, ⟨p₁, p₂⟩⟩ hnot
    rw [hcumul_eval]
    have h0 : (if h₁ = k₁ ∧ h₂ = k₂ then (1 : ℂ) else if h₁ = k₂ ∧ h₂ = k₁ then -1 else 0) *
        (if p₁ = k₁ ∧ p₂ = k₂ then (1 : ℂ) else if p₁ = k₂ ∧ p₂ = k₁ then -1 else 0) = 0 := by
      by_cases h1 : h₁ = k₁ ∧ h₂ = k₂
      · by_cases p1 : p₁ = k₁ ∧ p₂ = k₂
        · exact absurd (by simp [S, h1.1, h1.2, p1.1, p1.2]) hnot
        · by_cases p2 : p₁ = k₂ ∧ p₂ = k₁
          · exact absurd (by simp [S, h1.1, h1.2, p2.1, p2.2]) hnot
          · simp [p1, p2]
      · by_cases h2 : h₁ = k₂ ∧ h₂ = k₁
        · by_cases p1 : p₁ = k₁ ∧ p₂ = k₂
          · exact absurd (by simp [S, h2.1, h2.2, p1.1, p1.2]) hnot
          · by_cases p2 : p₁ = k₂ ∧ p₂ = k₁
            · exact absurd (by simp [S, h2.1, h2.2, p2.1, p2.2]) hnot
            · simp [p1, p2]
        · simp [h1, h2]
    rw [h0, mul_zero]
  have hk_ne : k₁ ≠ k₂ := ne_of_lt hk
  have hS_sum :
      (∑ p ∈ S,
        Complex.exp (Complex.I * (x : ℂ) *
            (((boxMomentum L n p.2.1 - boxMomentum L n p.1.1 : ℝ) : ℂ)) +
          Complex.I * (y : ℂ) *
            (((boxMomentum L n p.2.2 - boxMomentum L n p.1.2 : ℝ) : ℂ))) *
          cumulativeRDMState {b} (slaterBasis n 2 α) ![⟨b, p.1.1⟩, ⟨b, p.1.2⟩]
            ![⟨b, p.2.1⟩, ⟨b, p.2.2⟩]) =
      2 - Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) *
            (((boxMomentum L n k₂ - boxMomentum L n k₁ : ℝ) : ℂ))) -
          Complex.exp (-Complex.I * ((x - y : ℝ) : ℂ) *
            (((boxMomentum L n k₂ - boxMomentum L n k₁ : ℝ) : ℂ))) := by
    dsimp [S]
    rw [Finset.sum_insert (by simp [hk_ne, hk_ne.symm]),
      Finset.sum_insert (by simp [hk_ne, hk_ne.symm]),
      Finset.sum_insert (by simp [hk_ne, hk_ne.symm]),
      Finset.sum_singleton]
    simp only [hcumul_eval, hk_ne, hk_ne.symm, and_self, ↓reduceIte,
      sub_self, Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, neg_mul]
    have he1 : Complex.I * (x : ℂ) * (((boxMomentum L n k₂ - boxMomentum L n k₁ : ℝ) : ℂ)) +
        Complex.I * (y : ℂ) * (((boxMomentum L n k₁ - boxMomentum L n k₂ : ℝ) : ℂ)) =
        Complex.I * ((x - y : ℝ) : ℂ) * (((boxMomentum L n k₂ - boxMomentum L n k₁ : ℝ) : ℂ)) := by
      push_cast; ring
    have he2 : Complex.I * (x : ℂ) * (((boxMomentum L n k₁ - boxMomentum L n k₂ : ℝ) : ℂ)) +
        Complex.I * (y : ℂ) * (((boxMomentum L n k₂ - boxMomentum L n k₁ : ℝ) : ℂ)) =
        -(Complex.I * ((x - y : ℝ) : ℂ) *
          (((boxMomentum L n k₂ - boxMomentum L n k₁ : ℝ) : ℂ))) := by
      push_cast; ring
    rw [he1, he2]; ring
  rw [hS_sum]
  have hbox_all : ∀ j : Fin 2, (![x, y] : Fin 2 → ℝ) j ∈ boxIoo L (α.1 j).box := by
    intro j; fin_cases j
    · exact hx
    · exact hy
  rw [waveletStateWave_of_mem L α.1 hbox_all]
  have hgs_norm : ‖((boxGirardeauSign α.1 ![x, y] : ℝ) : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, boxGirardeauSign_def, Finset.abs_prod]
    refine Finset.prod_eq_one fun p _ ↦ ?_
    have h01 : p.1.1 = 0 ∧ p.1.2 = 1 := by
      have hlt := p.2.1; have h1 := p.1.1.isLt; have h2 := p.1.2.isLt; omega
    rw [h01.1, h01.2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · rw [Real.sign_of_neg (sub_neg.mpr hlt), abs_neg, abs_one]
    · rw [Real.sign_of_pos (sub_pos.mpr hgt), abs_one]
  have hfilt_univ : Finset.univ.filter (IsBoxPreservingPerm α.1) = Finset.univ := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBoxPreservingPerm_iff,
      iff_true]
    intro j
    have h1 : (α.1 (σ j)).box = b := by generalize σ j = k; fin_cases k <;> rfl
    have h2 : (α.1 j).box = b := by fin_cases j <;> rfl
    exact h1.trans h2.symm
  have hperm_sum :
      (∑ σ ∈ Finset.univ.filter (IsBoxPreservingPerm α.1),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          Complex.exp (Complex.I * ∑ j : Fin 2,
            ((![x, y] j * modeMomentum L (α.1 (σ j)) : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((x * boxMomentum L n k₁ + y * boxMomentum L n k₂ : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((x * boxMomentum L n k₂ + y * boxMomentum L n k₁ : ℝ) : ℂ)) := by
    rw [hfilt_univ, perm_fin2_univ, Finset.sum_insert (by
      intro h; have h1 : (1 : Equiv.Perm (Fin 2)) = Equiv.swap 0 1 := Finset.mem_singleton.mp h
      have := congr_arg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h1; simp at this),
      Finset.sum_singleton, map_one, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
      Fin.sum_univ_two, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, α, modeMomentum_apply]
    push_cast; ring_nf
  rw [norm_mul, hgs_norm, mul_one, norm_mul, hperm_sum]
  have hpref :
      ‖(((n : ℝ) ^ ((2 : ℕ) / (2 : ℝ)) /
          (L ^ ((2 : ℕ) / (2 : ℝ)) *
            ∏ c : Fin n, ((boxParticleCount α.1 c).factorial : ℝ)) : ℝ) : ℂ)‖ ^ 2 =
      ((n : ℝ) / L) ^ 2 / 4 := by
    rw [prod_boxParticleCount_two_same b k₁ k₂, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hexp : ((2 : ℕ) : ℝ) / (2 : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one, Real.rpow_one]
    ring
  have hnorm_diff :
      ((‖Complex.exp (Complex.I * ((x * boxMomentum L n k₁ + y * boxMomentum L n k₂ : ℝ) : ℂ)) -
        Complex.exp (Complex.I *
          ((x * boxMomentum L n k₂ + y * boxMomentum L n k₁ : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      2 - Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) *
            (((boxMomentum L n k₂ - boxMomentum L n k₁ : ℝ) : ℂ))) -
          Complex.exp (-Complex.I * ((x - y : ℝ) : ℂ) *
            (((boxMomentum L n k₂ - boxMomentum L n k₁ : ℝ) : ℂ))) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [map_sub, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    set a : ℝ := x * boxMomentum L n k₁ + y * boxMomentum L n k₂
    set c : ℝ := x * boxMomentum L n k₂ + y * boxMomentum L n k₁
    have ha : Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (-Complex.I * (a : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hc : Complex.exp (Complex.I * (c : ℂ)) * Complex.exp (-Complex.I * (c : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hac : Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (-Complex.I * (c : ℂ)) =
        Complex.exp (-Complex.I * ((x - y : ℝ) : ℂ) *
          (((boxMomentum L n k₂ - boxMomentum L n k₁ : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; dsimp [a, c]; push_cast; ring
    have hca : Complex.exp (Complex.I * (c : ℂ)) * Complex.exp (-Complex.I * (a : ℂ)) =
        Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) *
          (((boxMomentum L n k₂ - boxMomentum L n k₁ : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; dsimp [a, c]; push_cast; ring
    calc (Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (c : ℂ))) *
          (Complex.exp (-Complex.I * (a : ℂ)) - Complex.exp (-Complex.I * (c : ℂ)))
        = Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (-Complex.I * (a : ℂ)) +
            Complex.exp (Complex.I * (c : ℂ)) * Complex.exp (-Complex.I * (c : ℂ)) -
            Complex.exp (Complex.I * (c : ℂ)) * Complex.exp (-Complex.I * (a : ℂ)) -
            Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (-Complex.I * (c : ℂ)) := by ring
      _ = _ := by rw [ha, hc, hca, hac]; ring
  rw [mul_pow, hpref, Complex.ofReal_mul, Complex.ofReal_mul, hnorm_diff]
  push_cast; ring

/-- **Counterexample to the `1 / L^2` prefactor in `Eq. (611)`** (`n = 2, L = 1, N = 2`):
for `|⟨0, 0⟩, ⟨0, 1⟩⟩` at `x = 1/8, y = 3/8 ∈ (0, 1/2)`, the true density two-point function
`4 * ‖χ(x, y)‖^2 = 16`, whereas the `1 / L^2` formula gives `4 ≠ 16`. -/
theorem twoPointDensity_eq611_counterexample :
    let α : {α : Fin 2 → WaveletMode 2 // StrictMono α} :=
      ⟨![⟨0, 0⟩, ⟨0, 1⟩], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd hij (by decide)
                | exact (WaveletMode.lt_iff _ _).mpr (Or.inr ⟨rfl, by norm_num⟩)⟩
    twoPointDensity 1 (0 : Fin 2) (1 / 8) (3 / 8) (slaterBasis 2 2 α) = (16 : ℂ) ∧
      ((1 / (1 : ℝ) ^ 2 : ℝ) : ℂ) * ∑' p : (ℤ × ℤ) × (ℤ × ℤ),
        Complex.exp (Complex.I * ((1 / 8 : ℝ) : ℂ) *
            (((boxMomentum 1 2 p.2.1 - boxMomentum 1 2 p.1.1 : ℝ) : ℂ)) +
          Complex.I * ((3 / 8 : ℝ) : ℂ) *
            (((boxMomentum 1 2 p.2.2 - boxMomentum 1 2 p.1.2 : ℝ) : ℂ))) *
          cumulativeRDMState {(0 : Fin 2)} (slaterBasis 2 2 α) ![⟨0, p.1.1⟩, ⟨0, p.1.2⟩]
            ![⟨0, p.2.1⟩, ⟨0, p.2.2⟩] = (4 : ℂ) ∧
      twoPointDensity 1 (0 : Fin 2) (1 / 8) (3 / 8) (slaterBasis 2 2 α) ≠
        ((1 / (1 : ℝ) ^ 2 : ℝ) : ℂ) * ∑' p : (ℤ × ℤ) × (ℤ × ℤ),
          Complex.exp (Complex.I * ((1 / 8 : ℝ) : ℂ) *
              (((boxMomentum 1 2 p.2.1 - boxMomentum 1 2 p.1.1 : ℝ) : ℂ)) +
            Complex.I * ((3 / 8 : ℝ) : ℂ) *
              (((boxMomentum 1 2 p.2.2 - boxMomentum 1 2 p.1.2 : ℝ) : ℂ))) *
            cumulativeRDMState {(0 : Fin 2)} (slaterBasis 2 2 α) ![⟨0, p.1.1⟩, ⟨0, p.1.2⟩]
              ![⟨0, p.2.1⟩, ⟨0, p.2.2⟩] := by
  intro α
  have hx : (1 / 8 : ℝ) ∈ boxIoo 1 (0 : Fin 2) := by rw [mem_boxIoo_iff]; norm_num
  have hy : (3 / 8 : ℝ) ∈ boxIoo 1 (0 : Fin 2) := by rw [mem_boxIoo_iff]; norm_num
  have h16 : twoPointDensity 1 (0 : Fin 2) (1 / 8) (3 / 8) (slaterBasis 2 2 α) = (16 : ℂ) := by
    rw [twoPointDensity_twoParticle_eq_wavefunction_normSq one_pos (by decide : 0 < 2) (0 : Fin 2)
      (by norm_num : (0 : ℤ) < 1) hx hy (by norm_num)]
    have hbox_all : ∀ j : Fin 2, (![(1 / 8 : ℝ), (3 / 8 : ℝ)] : Fin 2 → ℝ) j ∈
        boxIoo 1 (α.1 j).box := by
      intro j; fin_cases j
      · exact hx
      · exact hy
    rw [waveletStateWave_of_mem 1 α.1 hbox_all]
    have hgs : ‖((boxGirardeauSign α.1 ![1 / 8, 3 / 8] : ℝ) : ℂ)‖ = 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, boxGirardeauSign_def, Finset.abs_prod]
      refine Finset.prod_eq_one fun p _ ↦ ?_
      have h01 : p.1.1 = 0 ∧ p.1.2 = 1 := by
        have hlt := p.2.1; have h1 := p.1.1.isLt; have h2 := p.1.2.isLt; omega
      rw [h01.1, h01.2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [Real.sign_of_neg (by norm_num : (1 / 8 : ℝ) - 3 / 8 < 0), abs_neg, abs_one]
    have hfilt : Finset.univ.filter (IsBoxPreservingPerm α.1) = Finset.univ := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBoxPreservingPerm_iff,
        iff_true]
      intro j
      have h1 : (α.1 (σ j)).box = 0 := by generalize σ j = k; fin_cases k <;> rfl
      have h2 : (α.1 j).box = 0 := by fin_cases j <;> rfl
      exact h1.trans h2.symm
    rw [norm_mul, hgs, mul_one, norm_mul, hfilt]
    have hsum :
        (∑ σ : Equiv.Perm (Fin 2),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin 2,
              ((![(1 / 8 : ℝ), 3 / 8] j * modeMomentum 1 (α.1 (σ j)) : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
      rw [perm_fin2_univ, Finset.sum_insert (by
        intro h; have h1 : (1 : Equiv.Perm (Fin 2)) = Equiv.swap 0 1 := Finset.mem_singleton.mp h
        have := congr_arg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h1; simp at this),
        Finset.sum_singleton, map_one, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
      simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
        Fin.sum_univ_two, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, α, modeMomentum_apply,
        boxMomentum_apply]
      push_cast; ring_nf
    rw [hsum]
    have he1 : Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
      rw [show Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ) =
          (Real.pi / 2 : ℂ) * Complex.I + Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_pi_mul_I]; ring
    have he2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_pi_div_two_mul_I]
    rw [he1, he2, show (-Complex.I - Complex.I : ℂ) = (-2 : ℂ) * Complex.I by ring,
      norm_mul, Complex.norm_I, mul_one, show ‖(-2 : ℂ)‖ = 2 by norm_num]
    have hpref :
        ‖((((2 : ℕ) : ℝ) ^ ((2 : ℕ) / (2 : ℝ)) /
            ((1 : ℝ) ^ ((2 : ℕ) / (2 : ℝ)) *
              ∏ c : Fin 2, ((boxParticleCount α.1 c).factorial : ℝ)) : ℝ) : ℂ)‖ ^ 2 = 1 := by
      rw [prod_boxParticleCount_two_same (0 : Fin 2) 0 1, Complex.norm_real]
      have hexp : ((2 : ℕ) : ℝ) / (2 : ℝ) = 1 := by norm_num
      rw [hexp, Real.rpow_one, Real.rpow_one]; norm_num
    rw [mul_pow, hpref]; norm_num
  have h4 : ((1 / (1 : ℝ) ^ 2 : ℝ) : ℂ) * ∑' p : (ℤ × ℤ) × (ℤ × ℤ),
      Complex.exp (Complex.I * ((1 / 8 : ℝ) : ℂ) *
          (((boxMomentum 1 2 p.2.1 - boxMomentum 1 2 p.1.1 : ℝ) : ℂ)) +
        Complex.I * ((3 / 8 : ℝ) : ℂ) *
          (((boxMomentum 1 2 p.2.2 - boxMomentum 1 2 p.1.2 : ℝ) : ℂ))) *
        cumulativeRDMState {(0 : Fin 2)} (slaterBasis 2 2 α) ![⟨0, p.1.1⟩, ⟨0, p.1.2⟩]
          ![⟨0, p.2.1⟩, ⟨0, p.2.2⟩] = (4 : ℂ) := by
    rw [twoPointDensity_def] at h16
    norm_num at h16 ⊢
    linear_combination h16 / 4
  exact ⟨h16, h4, by rw [h16, h4]; norm_num⟩

/-- Exact finite-cutoff algebraic factorization of the `2 × 2` determinant in the density two-point
function (`Eq. 978 → Eq. 988` repaired with `(n / L)^2` and `K_box` shifts `δ, δ' ∈ ℤ`):
splitting the `2 × 2` determinant yields the product of one-point densities minus the off-diagonal
exchange sum. -/
theorem twoPointDensity_det_factorization (L x y : ℝ) {n N : ℕ} (A : ℤ → Fin N → ℂ)
    (I : Finset ℤ) :
    (((n : ℝ) / L) ^ 2 : ℂ) *
      ∑ h₁ ∈ I, ∑ h₂ ∈ I, ∑ p₁ ∈ I, ∑ p₂ ∈ I, ∑ q₁ : Fin N, ∑ q₂ : Fin N,
        Complex.exp (Complex.I * (x : ℂ) * (((boxMomentum L n p₁ - boxMomentum L n h₁ : ℝ) : ℂ)) +
          Complex.I * (y : ℂ) * (((boxMomentum L n p₂ - boxMomentum L n h₂ : ℝ) : ℂ))) *
          (Matrix.of ![
            ![A h₁ q₁ * starRingEnd ℂ (A p₁ q₁), A h₁ q₁ * starRingEnd ℂ (A p₁ q₂)],
            ![A h₂ q₂ * starRingEnd ℂ (A p₂ q₁), A h₂ q₂ * starRingEnd ℂ (A p₂ q₂)]]).det =
    ((((n : ℝ) / L : ℂ) * ∑ h ∈ I, ∑ p ∈ I, ∑ q : Fin N,
        Complex.exp (Complex.I * (x : ℂ) * (((boxMomentum L n p - boxMomentum L n h : ℝ) : ℂ))) *
          (A h q * starRingEnd ℂ (A p q))) *
      (((n : ℝ) / L : ℂ) * ∑ h ∈ I, ∑ p ∈ I, ∑ q : Fin N,
        Complex.exp (Complex.I * (y : ℂ) * (((boxMomentum L n p - boxMomentum L n h : ℝ) : ℂ))) *
          (A h q * starRingEnd ℂ (A p q)))) -
    (((n : ℝ) / L) ^ 2 : ℂ) *
      ∑ q₁ : Fin N, ∑ q₂ : Fin N,
        (∑ h₁ ∈ I, ∑ p₂ ∈ I,
          Complex.exp (Complex.I * ((y - x : ℝ) : ℂ) * (boxMomentum L n h₁ : ℂ) +
            Complex.I * (y : ℂ) * (((boxMomentum L n p₂ - boxMomentum L n h₁ : ℝ) : ℂ))) *
            (A h₁ q₁ * starRingEnd ℂ (A p₂ q₁))) *
        (∑ h₂ ∈ I, ∑ p₁ ∈ I,
          Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) * (boxMomentum L n h₂ : ℂ) +
            Complex.I * (x : ℂ) * (((boxMomentum L n p₁ - boxMomentum L n h₂ : ℝ) : ℂ))) *
            (A h₂ q₂ * starRingEnd ℂ (A p₁ q₂))) := by
  have hdet (h₁ h₂ p₁ p₂ : ℤ) (q₁ q₂ : Fin N) :
      (Matrix.of ![
        ![A h₁ q₁ * starRingEnd ℂ (A p₁ q₁), A h₁ q₁ * starRingEnd ℂ (A p₁ q₂)],
        ![A h₂ q₂ * starRingEnd ℂ (A p₂ q₁), A h₂ q₂ * starRingEnd ℂ (A p₂ q₂)]]).det =
      (A h₁ q₁ * starRingEnd ℂ (A p₁ q₁)) * (A h₂ q₂ * starRingEnd ℂ (A p₂ q₂)) -
        (A h₁ q₁ * starRingEnd ℂ (A p₂ q₁)) * (A h₂ q₂ * starRingEnd ℂ (A p₁ q₂)) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  let D : ℤ → ℤ → Fin N → ℂ := fun h p q ↦
    Complex.exp (Complex.I * (x : ℂ) * (((boxMomentum L n p - boxMomentum L n h : ℝ) : ℂ))) *
      (A h q * starRingEnd ℂ (A p q))
  let E : ℤ → ℤ → Fin N → ℂ := fun h p q ↦
    Complex.exp (Complex.I * (y : ℂ) * (((boxMomentum L n p - boxMomentum L n h : ℝ) : ℂ))) *
      (A h q * starRingEnd ℂ (A p q))
  let P : ℤ → ℤ → Fin N → ℂ := fun h p q ↦
    Complex.exp (Complex.I * ((y - x : ℝ) : ℂ) * (boxMomentum L n h : ℂ) +
      Complex.I * (y : ℂ) * (((boxMomentum L n p - boxMomentum L n h : ℝ) : ℂ))) *
      (A h q * starRingEnd ℂ (A p q))
  let Q : ℤ → ℤ → Fin N → ℂ := fun h p q ↦
    Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) * (boxMomentum L n h : ℂ) +
      Complex.I * (x : ℂ) * (((boxMomentum L n p - boxMomentum L n h : ℝ) : ℂ))) *
      (A h q * starRingEnd ℂ (A p q))
  have hterm (h₁ h₂ p₁ p₂ : ℤ) (q₁ q₂ : Fin N) :
      Complex.exp (Complex.I * (x : ℂ) * (((boxMomentum L n p₁ - boxMomentum L n h₁ : ℝ) : ℂ)) +
          Complex.I * (y : ℂ) * (((boxMomentum L n p₂ - boxMomentum L n h₂ : ℝ) : ℂ))) *
        (Matrix.of ![
          ![A h₁ q₁ * starRingEnd ℂ (A p₁ q₁), A h₁ q₁ * starRingEnd ℂ (A p₁ q₂)],
          ![A h₂ q₂ * starRingEnd ℂ (A p₂ q₁), A h₂ q₂ * starRingEnd ℂ (A p₂ q₂)]]).det =
      D h₁ p₁ q₁ * E h₂ p₂ q₂ - P h₁ p₂ q₁ * Q h₂ p₁ q₂ := by
    rw [hdet, mul_sub]
    congr 1
    · dsimp [D, E]; rw [Complex.exp_add]; ring
    · dsimp [P, Q]
      have hexp2 :
          Complex.exp (Complex.I * (x : ℂ) * (((boxMomentum L n p₁ - boxMomentum L n h₁ : ℝ) : ℂ)) +
              Complex.I * (y : ℂ) * (((boxMomentum L n p₂ - boxMomentum L n h₂ : ℝ) : ℂ))) =
          Complex.exp (Complex.I * ((y - x : ℝ) : ℂ) * (boxMomentum L n h₁ : ℂ) +
              Complex.I * (y : ℂ) * (((boxMomentum L n p₂ - boxMomentum L n h₁ : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) * (boxMomentum L n h₂ : ℂ) +
              Complex.I * (x : ℂ) * (((boxMomentum L n p₁ - boxMomentum L n h₂ : ℝ) : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp2]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, mul_sub]
  have h1 :
      (∑ h₁ ∈ I, ∑ h₂ ∈ I, ∑ p₁ ∈ I, ∑ p₂ ∈ I, ∑ q₁ : Fin N, ∑ q₂ : Fin N,
        D h₁ p₁ q₁ * E h₂ p₂ q₂) =
      (∑ h ∈ I, ∑ p ∈ I, ∑ q : Fin N, D h p q) *
        (∑ h ∈ I, ∑ p ∈ I, ∑ q : Fin N, E h p q) := by
    have hstep1 : ∀ h₁ h₂ p₁ p₂ : ℤ,
        (∑ q₁ : Fin N, ∑ q₂ : Fin N, D h₁ p₁ q₁ * E h₂ p₂ q₂) =
        (∑ q₁ : Fin N, D h₁ p₁ q₁) * (∑ q₂ : Fin N, E h₂ p₂ q₂) := fun h₁ h₂ p₁ p₂ ↦ by
      rw [Finset.sum_mul_sum]
    simp_rw [hstep1]
    have hstep2 : ∀ h₁ h₂ : ℤ,
        (∑ p₁ ∈ I, ∑ p₂ ∈ I, (∑ q₁ : Fin N, D h₁ p₁ q₁) * (∑ q₂ : Fin N, E h₂ p₂ q₂)) =
        (∑ p₁ ∈ I, ∑ q₁ : Fin N, D h₁ p₁ q₁) * (∑ p₂ ∈ I, ∑ q₂ : Fin N, E h₂ p₂ q₂) :=
      fun h₁ h₂ ↦ by rw [Finset.sum_mul_sum]
    simp_rw [hstep2]
    rw [Finset.sum_mul_sum]
  have h2 :
      (∑ h₁ ∈ I, ∑ h₂ ∈ I, ∑ p₁ ∈ I, ∑ p₂ ∈ I, ∑ q₁ : Fin N, ∑ q₂ : Fin N,
        P h₁ p₂ q₁ * Q h₂ p₁ q₂) =
      ∑ q₁ : Fin N, ∑ q₂ : Fin N,
        (∑ h₁ ∈ I, ∑ p₂ ∈ I, P h₁ p₂ q₁) * (∑ h₂ ∈ I, ∑ p₁ ∈ I, Q h₂ p₁ q₂) := by
    have hswap (f : ℤ → ℤ → ℤ → ℤ → ℂ) :
        (∑ h₁ ∈ I, ∑ h₂ ∈ I, ∑ p₁ ∈ I, ∑ p₂ ∈ I, f h₁ h₂ p₁ p₂) =
        ∑ h₁ ∈ I, ∑ p₂ ∈ I, ∑ h₂ ∈ I, ∑ p₁ ∈ I, f h₁ h₂ p₁ p₂ := by
      refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
      trans ∑ h₂ ∈ I, ∑ p₂ ∈ I, ∑ p₁ ∈ I, f h₁ h₂ p₁ p₂
      · refine Finset.sum_congr rfl fun h₂ _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    calc (∑ h₁ ∈ I, ∑ h₂ ∈ I, ∑ p₁ ∈ I, ∑ p₂ ∈ I, ∑ q₁ : Fin N, ∑ q₂ : Fin N,
            P h₁ p₂ q₁ * Q h₂ p₁ q₂)
        = ∑ q₁ : Fin N, ∑ q₂ : Fin N, ∑ h₁ ∈ I, ∑ h₂ ∈ I, ∑ p₁ ∈ I, ∑ p₂ ∈ I,
            P h₁ p₂ q₁ * Q h₂ p₁ q₂ := by
          conv_lhs =>
            arg 2; ext h₁; arg 2; ext h₂; arg 2; ext p₁; rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext h₁; arg 2; ext h₂; rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext h₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
          conv_lhs =>
            arg 2; ext h₁; arg 2; ext h₂; arg 2; ext p₁; rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext h₁; arg 2; ext h₂; rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext h₁; rw [Finset.sum_comm]
          exact Finset.sum_comm
      _ = ∑ q₁ : Fin N, ∑ q₂ : Fin N,
            (∑ h₁ ∈ I, ∑ p₂ ∈ I, P h₁ p₂ q₁) * (∑ h₂ ∈ I, ∑ p₁ ∈ I, Q h₂ p₁ q₂) := by
          refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
          rw [hswap (fun h₁ h₂ p₁ p₂ ↦ P h₁ p₂ q₁ * Q h₂ p₁ q₂)]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [h1, h2]
  change (((n : ℝ) / L) ^ 2 : ℂ) *
      ((∑ h ∈ I, ∑ p ∈ I, ∑ q : Fin N, D h p q) * (∑ h ∈ I, ∑ p ∈ I, ∑ q : Fin N, E h p q)) - _ =
    (((n : ℝ) / L : ℂ) * (∑ h ∈ I, ∑ p ∈ I, ∑ q : Fin N, D h p q)) *
      (((n : ℝ) / L : ℂ) * (∑ h ∈ I, ∑ p ∈ I, ∑ q : Fin N, E h p q)) - _
  ring

/-! ### 4. Inter-Box Boundary Single-Particle Green's Function (§4.4.2, Eqs. 706–722) -/

/-- Exact left boundary coordinate `(b - 1) L / n` of box `b : Fin n` (repairing the `(b - 1) n / L`
typo in `main.tex` `L708`). -/
def boxLeftBoundary (L : ℝ) {n : ℕ} (b : Fin n) : ℝ :=
  (b.val : ℝ) * L / (n : ℝ)

theorem boxLeftBoundary_def (L : ℝ) {n : ℕ} (b : Fin n) :
    boxLeftBoundary L b = (b.val : ℝ) * L / (n : ℝ) := by rfl

/-- At the left boundary `x = boxLeftBoundary L b`, every box plane wave `exp(i x α_m)` equals `1`,
so the single-particle mode value is `√(n / L)` (giving the `n / L` amplitude in `Eq. 711`). -/
theorem exp_boxLeftBoundary_mul_boxMomentum {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (b : Fin n) (m : ℤ) :
    Complex.exp (Complex.I * ((boxLeftBoundary L b * boxMomentum L n m : ℝ) : ℂ)) = 1 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have harg : Complex.I * ((boxLeftBoundary L b * boxMomentum L n m : ℝ) : ℂ) =
      (((b.val : ℤ) * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [boxLeftBoundary_def, boxMomentum_apply]
    have hreal : (b.val : ℝ) * L / (n : ℝ) * (2 * Real.pi * (n : ℝ) * (m : ℝ) / L) =
        ((b.val : ℤ) * m : ℤ) * (2 * Real.pi) := by
      push_cast; field_simp [hL, hnR]
    rw [hreal]; push_cast; ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

/-- Repaired inter-box boundary single-particle Green's function (`Eq. 718` with exact `n / L`
normalization) expressed in terms of `ρ_{b₁, b₂}^{cumul}` over a finite cutoff `I : Finset ℤ`. -/
def boundaryGreenFromCumul (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ) (b₁ b₂ : Fin n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α}) (I : Finset ℤ) : ℂ :=
  ((n : ℝ) / L : ℂ) * ∑ l ∈ I, ∑ m ∈ I,
    evolvedCumulativeRDM L hL hn hv t {b₁, b₂} α₀ ![⟨b₁, l⟩] ![⟨b₂, m⟩]

/-- Repaired `ψ_t` expansion of the boundary single-particle Green's function (`Eq. 722` with
`n / L`, upper limit `N`, and true `ψ_t(λ̄, α_q) ψ_t(μ̄, α_q)^*` argument order). -/
def boundaryGreenFromPsi (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ) (b₁ b₂ : Fin n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α}) (I : Finset ℤ) : ℂ :=
  ((n : ℝ) / L : ℂ) * ∑ q : Fin N, ∑ l ∈ I, ∑ m ∈ I,
    dressedPsi L hL hn hv t ⟨b₁, l⟩ (α₀.1 q) *
      starRingEnd ℂ (dressedPsi L hL hn hv t ⟨b₂, m⟩ (α₀.1 q))

/-- **Equivalence of `Eq. (718)` and `Eq. (722)` (repaired)**: by Theorem 2 (`M = 1, S = {b₁, b₂}`),
`boundaryGreenFromCumul` equals `boundaryGreenFromPsi` for every `N ≥ 1`. -/
theorem boundaryGreenFromCumul_eq_fromPsi (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n)
    (hN : 1 ≤ N) {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ) (b₁ b₂ : Fin n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α}) (I : Finset ℤ) :
    boundaryGreenFromCumul L hL hn hv t b₁ b₂ α₀ I =
      boundaryGreenFromPsi L hL hn hv t b₁ b₂ α₀ I := by
  dsimp [boundaryGreenFromCumul, boundaryGreenFromPsi]
  congr 1
  have hterm (l m : ℤ) :
      evolvedCumulativeRDM L hL hn hv t {b₁, b₂} α₀ ![⟨b₁, l⟩] ![⟨b₂, m⟩] =
        ∑ q : Fin N, dressedPsi L hL hn hv t ⟨b₁, l⟩ (α₀.1 q) *
          starRingEnd ℂ (dressedPsi L hL hn hv t ⟨b₂, m⟩ (α₀.1 q)) := by
    rw [evolvedCumulativeRDM_pair_eq_det L hL hn hv t b₁ b₂ α₀ hN
      (fun i ↦ by fin_cases i; exact Or.inl rfl) (fun i ↦ by fin_cases i; exact Or.inr rfl)]
    let e : (Fin 1 → Fin N) ≃ Fin N := Equiv.funUnique (Fin 1) (Fin N)
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [cumulRDMDetTerm_def, Matrix.det_fin_one, Matrix.of_apply]
    rfl
  simp_rw [hterm]
  conv_lhs =>
    arg 2; ext l; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- **Counterexample to the `1 / L` prefactor in `Eqs. (711, 718, 722)`**:
for `n = 2`, `L = 1`, `b₁ = 0`, `b₂ = 1`, the genuine `waveletModeFun` right-hand limits at
`boxLeftBoundary 1 0` and `boxLeftBoundary 1 1` both equal `√(n/L) = √2`, giving product `n / L = 2`
on `boxIoo 1 0 × boxIoo 1 1`; on the `N = 2` (even) normalized state
`Ψ = (1 / √2) (|⟨0, 0⟩, ⟨1, 1⟩⟩ + |⟨1, 0⟩, ⟨1, 1⟩⟩)`, the true `n / L`-normalized boundary Green
value is `1`, whereas the `1 / L`-prefactored `Eq. (718)` formula gives `1 / 2 ≠ 1`. -/
theorem boundaryGreen_eq711_counterexample :
    let α₁ : {α : Fin 2 → WaveletMode 2 // StrictMono α} :=
      ⟨![⟨0, 0⟩, ⟨1, 1⟩], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd hij (by decide)
                | exact (WaveletMode.lt_iff _ _).mpr (Or.inl (by decide))⟩
    let α₂ : {α : Fin 2 → WaveletMode 2 // StrictMono α} :=
      ⟨![⟨1, 0⟩, ⟨1, 1⟩], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd hij (by decide)
                | exact (WaveletMode.lt_iff _ _).mpr (Or.inr ⟨rfl, by norm_num⟩)⟩
    let Ψ : SlaterSector 2 2 :=
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (slaterBasis 2 2 α₁ + slaterBasis 2 2 α₂)
    (Filter.Tendsto (fun x ↦ waveletModeFun 1 (⟨0, 0⟩ : WaveletMode 2) x)
        (nhdsWithin (boxLeftBoundary 1 (0 : Fin 2)) (boxIoo 1 (0 : Fin 2)))
        (nhds (Real.sqrt 2 : ℂ)) ∧
      Filter.Tendsto (fun y ↦ waveletModeFun 1 (⟨1, 0⟩ : WaveletMode 2) y)
        (nhdsWithin (boxLeftBoundary 1 (1 : Fin 2)) (boxIoo 1 (1 : Fin 2)))
        (nhds (Real.sqrt 2 : ℂ))) ∧
      (∀ x ∈ boxIoo 1 (0 : Fin 2), ∀ y ∈ boxIoo 1 (1 : Fin 2),
        starRingEnd ℂ (waveletModeFun 1 (⟨0, 0⟩ : WaveletMode 2) x) *
          waveletModeFun 1 (⟨1, 0⟩ : WaveletMode 2) y = (((2 : ℕ) : ℝ) / (1 : ℝ) : ℂ)) ∧
      (∀ x ∈ boxIoo 1 (0 : Fin 2), ∀ y ∈ boxIoo 1 (1 : Fin 2),
        starRingEnd ℂ (waveletModeFun 1 (⟨0, 0⟩ : WaveletMode 2) x) *
          waveletModeFun 1 (⟨1, 0⟩ : WaveletMode 2) y *
          cumulativeRDMState {(0 : Fin 2), 1} Ψ ![⟨0, 0⟩] ![⟨1, 0⟩] = (1 : ℂ)) ∧
      ((1 / (1 : ℝ) : ℝ) : ℂ) * ∑ l ∈ ({0} : Finset ℤ), ∑ m ∈ ({0} : Finset ℤ),
        cumulativeRDMState {(0 : Fin 2), 1} Ψ ![⟨0, l⟩] ![⟨1, m⟩] = (1 / 2 : ℂ) ∧
      (1 : ℂ) ≠ (1 / 2 : ℂ) := by
  intro α₁ α₂ Ψ
  have hwf (b : Fin 2) {x : ℝ} (hx : x ∈ boxIoo 1 b) :
      waveletModeFun 1 (⟨b, 0⟩ : WaveletMode 2) x = (Real.sqrt 2 : ℂ) := by
    rw [waveletModeFun_of_mem 1 ⟨b, 0⟩ hx, modeMomentum_apply, boxMomentum_apply]
    simp [Real.sqrt_one]
  have hprod : ∀ x ∈ boxIoo 1 (0 : Fin 2), ∀ y ∈ boxIoo 1 (1 : Fin 2),
      starRingEnd ℂ (waveletModeFun 1 (⟨0, 0⟩ : WaveletMode 2) x) *
        waveletModeFun 1 (⟨1, 0⟩ : WaveletMode 2) y = (((2 : ℕ) : ℝ) / (1 : ℝ) : ℂ) := by
    intro x hx y hy
    rw [hwf 0 hx, hwf 1 hy, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt two_pos.le]
    norm_num
  have hα_ne : α₁ ≠ α₂ := fun h ↦ by
    have := congr_arg (fun a : {α : Fin 2 → WaveletMode 2 // StrictMono α} ↦ a.1 0) h
    simp [α₁, α₂] at this
  have hinner_b (a b : {α : Fin 2 → WaveletMode 2 // StrictMono α}) :
      ⟪slaterBasis 2 2 a, slaterBasis 2 2 b⟫_ℂ = if a = b then 1 else 0 :=
    orthonormal_iff_ite.mp (slaterBasis 2 2).orthonormal a b
  have hinner_bΨ (a : {α : Fin 2 → WaveletMode 2 // StrictMono α}) :
      ⟪slaterBasis 2 2 a, Ψ⟫_ℂ =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((if a = α₁ then 1 else 0) + (if a = α₂ then 1 else 0)) := by
    change ⟪slaterBasis 2 2 a,
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • (slaterBasis 2 2 α₁ + slaterBasis 2 2 α₂)⟫_ℂ = _
    rw [inner_smul_right, inner_add_right, hinner_b a α₁, hinner_b a α₂]
  let R₁ : {R : Fin 1 → WaveletMode 2 // StrictMono R} :=
    ⟨![⟨1, 1⟩], fun i j hij ↦ by omega⟩
  have hcumul : cumulativeRDMState {(0 : Fin 2), 1} Ψ ![⟨0, 0⟩] ![⟨1, 0⟩] = (1 / 2 : ℂ) := by
    rw [cumulativeRDMState_eq_tsum {(0 : Fin 2), 1} Ψ (by omega : 1 ≤ 2)
      (fun i ↦ by fin_cases i; simp) (fun i ↦ by fin_cases i; simp), tsum_eq_single R₁]
    · have ha1 : appendModes (by omega : 1 ≤ 2) ![⟨0, 0⟩] R₁.1 = α₁.1 := by
        funext i; fin_cases i
        · exact (appendModes_castAdd (by omega : 1 ≤ 2) _ _ 0).trans rfl
        · exact (appendModes_natAdd (by omega : 1 ≤ 2) _ _ 0).trans rfl
      have ha2 : appendModes (by omega : 1 ≤ 2) ![⟨1, 0⟩] R₁.1 = α₂.1 := by
        funext i; fin_cases i
        · exact (appendModes_castAdd (by omega : 1 ≤ 2) _ _ 0).trans rfl
        · exact (appendModes_natAdd (by omega : 1 ≤ 2) _ _ 0).trans rfl
      rw [rdmTerm_def, ha1, ha2, slaterModeVec_strictMono, slaterModeVec_strictMono,
        hinner_bΨ α₁, hinner_bΨ α₂]
      simp only [hα_ne, hα_ne.symm, ↓reduceIte, add_zero, zero_add, mul_one, Complex.conj_ofReal,
        ← Complex.ofReal_mul]
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt two_pos.le]
      norm_num
    · intro R hR
      rw [rdmTerm_def]
      by_cases hInj : Function.Injective (appendModes (by omega : 1 ≤ 2) ![⟨0, 0⟩] R.1)
      · set β := sortedTuple (by omega : 1 ≤ 2) ![⟨0, 0⟩] R.1 hInj
        set σ := ((Matrix.strictMonoProdPermEquivInjective 2 (WaveletMode 2)).symm
          ⟨appendModes (by omega : 1 ≤ 2) ![⟨0, 0⟩] R.1, hInj⟩).2
        have hcomp : appendModes (by omega : 1 ≤ 2) ![⟨0, 0⟩] R.1 = β.1 ∘ σ :=
          strictMonoProdPerm_apply_symm hInj
        have hmem_range (w : WaveletMode 2) (hw : w ∈ Set.range β.1) :
            w = ⟨0, 0⟩ ∨ w = R.1 0 := by
          rcases hw with ⟨i, rfl⟩
          have heq := congr_fun hcomp (σ.symm i)
          simp only [Function.comp_apply, Equiv.apply_symm_apply] at heq
          rw [← heq]
          by_cases hi : (σ.symm i).val < 1
          · left
            have hi0 : σ.symm i = 0 := Fin.ext (by omega)
            rw [hi0]; exact (appendModes_castAdd (by omega : 1 ≤ 2) _ _ 0).trans rfl
          · right
            have hi1 : σ.symm i = 1 := Fin.ext (by have := (σ.symm i).isLt; omega)
            rw [hi1]; exact (appendModes_natAdd (by omega : 1 ≤ 2) _ _ 0).trans rfl
        have hne1 : β ≠ α₁ := fun hβ ↦ hR <| Subtype.ext <| funext fun i ↦ by
          fin_cases i
          have hmem : (⟨1, 1⟩ : WaveletMode 2) ∈ Set.range β.1 := by
            rw [hβ]; exact ⟨1, rfl⟩
          rcases hmem_range ⟨1, 1⟩ hmem with hc | hr
          · exact absurd (congr_arg WaveletMode.box hc) (by decide)
          · exact hr.symm
        have hne2 : β ≠ α₂ := fun hβ ↦ by
          have hmem : (⟨0, 0⟩ : WaveletMode 2) ∈ Set.range α₂.1 := by
            rw [← hβ]; refine ⟨σ 0, ?_⟩
            exact (congr_fun hcomp 0).symm.trans
              ((appendModes_castAdd (by omega : 1 ≤ 2) _ _ 0).trans rfl)
          rcases hmem with ⟨i, hi⟩
          fin_cases i <;> simp [α₂] at hi
        rw [slaterModeVec_of_injective β σ hcomp, inner_smul_left, hinner_bΨ β]
        simp [hne1, hne2]
      · rw [slaterModeVec_eq_zero_of_not_injective hInj, inner_zero_left, zero_mul]
  refine ⟨⟨tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦ (hwf 0 hx).symm),
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun y hy ↦ (hwf 1 hy).symm)⟩,
    hprod, fun x hx y hy ↦ by rw [hprod x hx y hy, hcumul]; norm_num, ?_, by norm_num⟩
  simp [hcumul]

end Papers.arxiv_2303_17494

end
