module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Błaszczyk, Anna Petiurenko, "Euler's
   Series for Sine and Cosine. An Interpretation in Nonstandard Analysis", arXiv:2304.01353
   (v1), https://arxiv.org/abs/2304.01353. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01353.EulerCalculusOfZeros
public import Papers.arxiv_2304_01353.EulerComplexExponential
public import Papers.arxiv_2304_01353.HyperfiniteTrigSeries

/-!
# Main Nonstandard Synthesis and Intended-Domain Witnesses

This module unites the ordered-field infinitesimal framework, Euler's calculus of zeros, Euclidean
and complex trigonometric identities, hyperreal and hypernatural calculus, hyperfinite
trigonometric series, and hypercomplex exponential formulas into a single verification of Euler's
seven nonstandard assumptions from Chapters VII and VIII of *Introductio in analysin infinitorum*,
together with concrete non-degenerate intended-domain witnesses on `(ℝ*, HyperNat, ℂ*)`.

## Main declarations

- `Papers.arxiv_2304_01353.euler_seven_assumptions_verified`: joint verification of all seven
  principles of Euler's infinitesimal toolbox in `(ℝ*, HyperNat)` (reciprocals of infinitesimals
  and infinite numbers, realization of finite products `N * ω = v`, hyperfinite binomial ratios,
  the hyperfinite binomial theorem `(1 + x) ^ N = hyperBinomSum 1 x N` and hyperfinite
  trigonometric binomial identities, sharp infinitesimal sine, cosine, and exponential laws, and
  McKinzie–Tuckey closeness of hyperfinite trigonometric and Taylor sums).
- `Papers.arxiv_2304_01353.euler_intended_domain_witness_pi_div_three`: concrete joint
  inhabitation of all main-theorem hypotheses by the infinite hypernatural `eulerN`, the
  transcendental assignable angle `π / 3`, and the nonzero infinitesimal `z = (π / 3) / eulerN`,
  recovering `1 / 2` and `√3 / 2` as standard parts of both the hyperfinite Taylor sums and the
  hypercomplex exponential averages in `ℂ*`.
- `Papers.arxiv_2304_01353.archimedean_real_vs_nonArchimedean_hyperreal`: sharp structural
  separation between the Dedekind-complete Archimedean field `ℝ` (with trivial infinitesimal set
  `{0}`) and the non-Archimedean hyperreal field `ℝ*` (with nonempty nonzero infinitesimals and
  infinitely large elements).

## Source correspondence

- `euler.tex:218-221` (Euler's seven nonstandard assumptions (1)–(7)):
  `Papers.arxiv_2304_01353.euler_seven_assumptions_verified`.
- `euler.tex:205-215, 409-422, 518-548` (Concrete non-degenerate realization at `v = π / 3` and
  infinite `N = [(1, 2, 3, ...)]`):
  `Papers.arxiv_2304_01353.euler_intended_domain_witness_pi_div_three`.
- `euler.tex:613-639` (Archimedean completeness of `ℝ` vs. non-Archimedean `ℝ*`):
  `Papers.arxiv_2304_01353.archimedean_real_vs_nonArchimedean_hyperreal`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_01353

open scoped Hyperreal Hypercomplex

/-- Complete verification of Euler's seven nonstandard assumptions (`euler.tex:218-221`, items
(1)–(7)) in the hyperreal field `ℝ*` and canonical nonstandard natural numbers `HyperNat`. -/
theorem euler_seven_assumptions_verified :
    (∀ x : ℝ*, x ≠ 0 → x ∈ infinitesimalSet ℝ* → x⁻¹ ∈ infiniteSet ℝ*) ∧
    (∀ x : ℝ*, x ∈ infiniteSet ℝ* → x⁻¹ ∈ infinitesimalSet ℝ*) ∧
    (∀ v : ℝ*, v ∈ finiteSet ℝ* →
      ∀ N : HyperNat, hyperNatToHyperreal N ∈ infiniteSet ℝ* →
        ∃ w ∈ infinitesimalSet ℝ*, hyperNatToHyperreal N * w = v) ∧
    (∀ N : HyperNat, hyperNatToHyperreal N ∈ infiniteSet ℝ* →
      ∀ K : HyperNat,
        ((1 : HyperNat) ≤ K →
          infinitelyClose
            ((hyperNatToHyperreal N - hyperNatToHyperreal K) /
              (hyperNatToHyperreal K * hyperNatToHyperreal N))
            (1 / hyperNatToHyperreal K)) ∧
        infinitelyClose
          (hyperNatToHyperreal (hyperChoose N K) /
            hyperNatPow (hyperNatToHyperreal N) K)
          (1 / hyperNatToHyperreal (hyperFactorial K))) ∧
    (∀ N : HyperNat,
      (∀ x : ℝ*, hyperNatPow (1 + x) N = hyperBinomSum 1 x N) ∧
      (∀ z : ℝ*,
        starCos (hyperNatToHyperreal N * z) = hyperTrigCosBinomSum N z ∧
        starSin (hyperNatToHyperreal N * z) = hyperTrigSinBinomSum N z)) ∧
    (∀ z : ℝ*, z ∈ infinitesimalSet ℝ* →
      infinitelyClose (starSin z) z ∧
      infinitelyClose (starCos z) 1 ∧
      (z ≠ 0 →
        infinitelyClose (starSin z / z) 1 ∧
        infinitelyClose ((starExp z - 1) / z) 1)) ∧
    (∀ N : HyperNat, hyperNatToHyperreal N ∈ infiniteSet ℝ* →
      ∀ v : ℝ*, v ∈ finiteSet ℝ* →
        infinitelyClose
          (hyperTrigCosBinomSum N (v / hyperNatToHyperreal N))
          (hyperTaylorCosSum N v) ∧
        infinitelyClose
          (hyperTrigSinBinomSum N (v / hyperNatToHyperreal N))
          (hyperTaylorSinSum N v)) := by
  refine ⟨fun x hx0 hx ↦ (inv_mem_infiniteSet_iff hx0).1 hx,
    fun x hx ↦ (inv_mem_nonzeroInfinitesimalSet_of_mem_infiniteSet hx).1,
    fun v hv N hN ↦ exists_infinitesimal_mul_eq_finite hN hv,
    fun N hN K ↦ ⟨fun hK ↦ hyper_sub_div_mul_infinitelyClose hN hK,
      hyperChoose_div_pow_infinitelyClose hN K⟩,
    fun N ↦ ⟨fun x ↦ hyperNatPow_one_add_eq_hyperBinomSum x N,
      fun z ↦ ⟨starCos_hyperNat_mul_eq N z, starSin_hyperNat_mul_eq N z⟩⟩,
    fun z hz ↦ ⟨starSin_infinitelyClose_self hz, starCos_infinitelyClose_one hz,
      fun hz0 ↦ ⟨starSin_div_infinitelyClose_one ⟨hz, hz0⟩,
        starExp_sub_one_div_infinitelyClose ⟨hz, hz0⟩⟩⟩,
    fun N hN v hv ↦ ⟨mckinzie_tuckey_cos_sum_infinitelyClose hN hv,
      mckinzie_tuckey_sin_sum_infinitelyClose hN hv⟩⟩

/-- Joint intended-domain non-vacuity and transcendental evaluation witness (`euler.tex:205-215,
409-422, 518-548`): instantiating `N = eulerN` (`[(1, 2, 3, ...)]`), `v = π / 3`, and
`z = (π / 3) / eulerN` simultaneously satisfies all hypotheses of Euler's hyperfinite sine,
cosine, and hypercomplex theorems and recovers standard parts `1 / 2` and `√3 / 2`. -/
theorem euler_intended_domain_witness_pi_div_three :
    let N : HyperNat := eulerN
    let v : ℝ* := ((Real.pi / 3 : ℝ) : ℝ*)
    let z : ℝ* := v / hyperNatToHyperreal N
    (Real.pi / 3 : ℝ) ∈ assignableSet ℝ ∧
    hyperNatToHyperreal N ∈ infiniteSet ℝ* ∧
    v ∈ assignableSet ℝ* ∧
    z ∈ nonzeroInfinitesimalSet ℝ* ∧
    hyperNatToHyperreal N * z = v ∧
    infinitelyClose (hyperTrigCosBinomSum N z) (hyperTaylorCosSum N v) ∧
    infinitelyClose (hyperTrigSinBinomSum N z) (hyperTaylorSinSum N v) ∧
    ArchimedeanClass.stdPart (hyperTaylorCosSum N v) = 1 / 2 ∧
    ArchimedeanClass.stdPart (hyperTaylorSinSum N v) = √3 / 2 ∧
    Hypercomplex.stdPart
      ((hyperComplexNatPow
          (1 + Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N +
        hyperComplexNatPow
          (1 - Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N) / 2) =
      ((1 / 2 : ℝ) : ℂ) ∧
    Hypercomplex.stdPart
      ((hyperComplexNatPow
          (1 + Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N -
        hyperComplexNatPow
          (1 - Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N) /
        (2 * Hypercomplex.I)) =
      ((√3 / 2 : ℝ) : ℂ) := by
  intro N v z
  have hN : hyperNatToHyperreal N ∈ infiniteSet ℝ* := eulerN_mem_infiniteSet
  have hpi_pos : (0 : ℝ) < Real.pi / 3 := by positivity
  have hv_mem : (Real.pi / 3 : ℝ) ∈ assignableSet ℝ := by
    rw [mem_assignableSet_iff, abs_of_pos hpi_pos]
    refine ⟨2, by omega, ?_, ?_⟩
    · norm_num
      linarith [Real.two_le_pi]
    · norm_num
      linarith [Real.pi_le_four]
  have hv_assign : v ∈ assignableSet ℝ* := by
    rw [mem_assignableSet_iff_archimedeanClass_eq_zero]
    exact Hyperreal.archimedeanClassMk_coe hpi_pos.ne'
  have hv_fin : v ∈ finiteSet ℝ* := assignableSet_subset_finiteSet ℝ* hv_assign
  have hz_mem : z ∈ nonzeroInfinitesimalSet ℝ* := by
    rw [show z = v * (hyperNatToHyperreal N)⁻¹ from div_eq_mul_inv v _, mul_comm]
    have hinv := inv_mem_nonzeroInfinitesimalSet_of_mem_infiniteSet hN
    refine ⟨infinitesimalSet_mul_assignable_mem hinv.1 hv_assign, ?_⟩
    exact mul_ne_zero hinv.2 (ne_zero_of_mem_assignableSet hv_assign)
  have hNz : hyperNatToHyperreal N * z = v :=
    mul_div_cancel₀ v (ne_zero_of_mem_infiniteSet hN)
  have hcos_close := mckinzie_tuckey_cos_sum_infinitelyClose hN hv_fin
  have hsin_close := mckinzie_tuckey_sin_sum_infinitelyClose hN hv_fin
  have hcos_std : ArchimedeanClass.stdPart (hyperTaylorCosSum N v) = 1 / 2 := by
    rw [stdPart_hyperTaylorCosSum_eq_cos hN (Real.pi / 3), Real.cos_pi_div_three]
  have hsin_std : ArchimedeanClass.stdPart (hyperTaylorSinSum N v) = √3 / 2 := by
    rw [stdPart_hyperTaylorSinSum_eq_sin hN (Real.pi / 3), Real.sin_pi_div_three]
  have hcos_cstd :
      Hypercomplex.stdPart
        ((hyperComplexNatPow
            (1 + Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N +
          hyperComplexNatPow
            (1 - Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N) / 2) =
        ((1 / 2 : ℝ) : ℂ) := by
    rw [stdPart_euler_complex_hyperfinite_cos hN (Real.pi / 3), Real.cos_pi_div_three]
  have hsin_cstd :
      Hypercomplex.stdPart
        ((hyperComplexNatPow
            (1 + Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N -
          hyperComplexNatPow
            (1 - Hypercomplex.I * (v : ℂ*) / (hyperNatToHyperreal N : ℂ*)) N) /
          (2 * Hypercomplex.I)) =
        ((√3 / 2 : ℝ) : ℂ) := by
    rw [stdPart_euler_complex_hyperfinite_sin hN (Real.pi / 3), Real.sin_pi_div_three]
  exact ⟨hv_mem, hN, hv_assign, hz_mem, hNz, hcos_close, hsin_close, hcos_std, hsin_std,
    hcos_cstd, hsin_cstd⟩

/-- Sharp contrast between the Dedekind-complete Archimedean ordered field `ℝ` and the
non-Archimedean hyperreal ordered field `ℝ*` (`euler.tex:613-639`). -/
theorem archimedean_real_vs_nonArchimedean_hyperreal :
    InfinitesimalTrivialProp ℝ ∧
    DedekindCompleteProp ℝ ∧
    ¬ InfinitesimalTrivialProp ℝ* ∧
    (nonzeroInfinitesimalSet ℝ*).Nonempty ∧
    (infiniteSet ℝ*).Nonempty := by
  have hreal_arch : Archimedean ℝ := inferInstance
  have hreal_triv : InfinitesimalTrivialProp ℝ :=
    (archimedean_tfae (F := ℝ)).out 1 4 |>.1 hreal_arch
  have hstar_not_triv : ¬ InfinitesimalTrivialProp ℝ* := by
    intro h
    exact hyperreal_not_archimedean ((archimedean_tfae (F := ℝ*)).out 4 1 |>.1 h)
  exact ⟨hreal_triv, dedekindComplete_real, hstar_not_triv,
    exists_nonzeroInfinitesimal_of_not_archimedean hyperreal_not_archimedean,
    exists_infinite_of_not_archimedean hyperreal_not_archimedean⟩

end Papers.arxiv_2304_01353
