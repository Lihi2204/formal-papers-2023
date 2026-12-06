module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf, "Boundedness of $p$-adic
   Hardy-Hilbert type integral operator on Block spaces", arXiv:2303.11652 (v1),
   https://arxiv.org/abs/2303.11652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11652.MorreySpaces

/-!
# Homogeneous Hardy--Hilbert Kernels, Slice Morrey Bounds, and Classical Specializations

This module formalizes the kernel infrastructure of `arXiv:2303.11652v1` in Lean with standard
axioms: nonnegative homogeneous kernels of degree $-1$, the Hardy--Hilbert series constant
$C_{r,\alpha}$, measurability and central Morrey membership of punctured $p$-adic kernel slices,
and the four classical specializations (Hilbert, Hardy, generalized Pólya, and
Hardy--Littlewood--Pólya kernels) with their sharp summability conditions, positivity, and series
identities.

## Main declarations

* `Papers.arxiv_2303_11652.IsHardyHilbertKernel`,
  `Papers.arxiv_2303_11652.hardyHilbertSeriesTerm`,
  `Papers.arxiv_2303_11652.SummableHardyHilbertKernel`,
  `Papers.arxiv_2303_11652.hardyHilbertConst`,
  `Papers.arxiv_2303_11652.eHardyHilbertConst`:
  nonnegative degree-$(-1)$ homogeneous kernels and the real and extended `ℝ≥0∞` Hardy--Hilbert
  constants $C_{r,\alpha}$.
* `Papers.arxiv_2303_11652.kernelSlice`,
  `Papers.arxiv_2303_11652.measurable_kernelSlice`,
  `Papers.arxiv_2303_11652.eCentralMorreyNorm_kernelSlice_le`,
  `Papers.arxiv_2303_11652.memCentralMorrey_kernelSlice`:
  punctured $p$-adic kernel slice $y \mapsto K(\|x\|_p, \|y\|_p)$ (extended by $0$ at $y = 0$),
  unconditional Borel measurability on $\mathbb{Q}_p$, and uniform membership in
  $M_{r',\alpha}(\mathbb{Q}_p)$ for conjugate exponents $(r, r')$.
* `Papers.arxiv_2303_11652.hilbertKernel`, `Papers.arxiv_2303_11652.hardyKernel`,
  `Papers.arxiv_2303_11652.polyaGenKernel`, `Papers.arxiv_2303_11652.hlpKernel`:
  concrete classical kernels together with `IsHardyHilbertKernel`, `SummableHardyHilbertKernel`,
  positivity `0 < C_{r,\alpha}`, and series / closed-form evaluations of $C_{r,\alpha}$.

## Source correspondence

* `main.tex` (Section 1, lines 102--137; Section 3, lines 381--490):
  - Homogeneous degree-$(-1)$ kernel hypothesis and constant $C_{r,\alpha}$ (Eq. (3.2),
    lines 102 and 384): `IsHardyHilbertKernel`, `hardyHilbertSeriesTerm`,
    `SummableHardyHilbertKernel`, `hardyHilbertConst`, `eHardyHilbertConst`,
    `eHardyHilbertConst_lt_top_iff_summable`, `toReal_eHardyHilbertConst`.
  - Absolute integrability engine via central Morrey membership of $y \mapsto K(\|x\|_p, \|y\|_p)$:
    `kernelSlice`, `measurable_kernelSlice`, `eCentralMorreyNorm_kernelSlice_le`,
    `memCentralMorrey_kernelSlice`.
  - Hilbert kernel (Eq. (1.2), Theorem 3.3, lines 109--116 and 428--439): `hilbertKernel`,
    `isHardyHilbertKernel_hilbertKernel`, `summableHardyHilbertKernel_hilbertKernel`,
    `hardyHilbertConst_hilbertKernel_eq`, `hardyHilbertConst_hilbertKernel_pos`.
  - Hardy kernel (Eq. (1.3), Theorem 3.4, lines 117--124 and 450--456): `hardyKernel`,
    `isHardyHilbertKernel_hardyKernel`, `summableHardyHilbertKernel_hardyKernel`,
    `hardyHilbertConst_hardyKernel_eq`, `hardyHilbertConst_hardyKernel_eq_div`,
    `hardyHilbertConst_hardyKernel_pos`.
  - Generalized Pólya and Hardy--Littlewood--Pólya kernels (Eq. (1.4),
    Theorem 3.5 and Remark 3.1, lines 125--137 and 467--489): `polyaGenKernel`,
    `isHardyHilbertKernel_polyaGenKernel`, `summableHardyHilbertKernel_polyaGenKernel`,
    `hardyHilbertConst_polyaGenKernel_eq`, `hardyHilbertConst_polyaGenKernel_pos`, `hlpKernel`,
    `hlpKernel_eq_polyaGenKernel_zero`, `isHardyHilbertKernel_hlpKernel`,
    `summableHardyHilbertKernel_hlpKernel`, `hardyHilbertConst_hlpKernel_eq`,
    `hardyHilbertConst_hlpKernel_pos`.

## Formalization Notes

None for kernel definitions and constant evaluations.
-/

public section

open Filter MeasureTheory Measure Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_11652

open scoped Papers.arxiv_2303_11652

private lemma prime_pos (p : ℕ) [Fact p.Prime] : (0 : ℝ) < p :=
  Nat.cast_pos.mpr (Fact.out : p.Prime).pos

private lemma one_lt_prime_real (p : ℕ) [Fact p.Prime] : (1 : ℝ) < p :=
  Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt

private lemma two_mul_one_sub_prime_inv_pos (p : ℕ) [Fact p.Prime] :
    0 < 2 * (1 - (p : ℝ)⁻¹) := by
  have hp1 : (1 : ℝ) < p := one_lt_prime_real p
  have hsub : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
  positivity

private lemma summable_int_iff_pos_and_neg {f : ℤ → ℝ} :
    Summable f ↔
      Summable (fun n : ℕ ↦ f (n + 1 : ℤ)) ∧ Summable (fun n : ℕ ↦ f (-(n + 1 : ℤ))) := by
  have hpos_iff : Summable (fun n : ℕ ↦ f (n + 1 : ℤ)) ↔ Summable (fun n : ℕ ↦ f (n : ℤ)) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ ↦ f (n : ℤ)) 1)
  rw [hpos_iff]
  refine ⟨fun hf ↦ ⟨hf.comp_injective Nat.cast_injective,
      hf.comp_injective fun _ _ h ↦ by omega⟩,
    fun ⟨h1, h2⟩ ↦ Summable.of_nat_of_neg_add_one h1 h2⟩

private lemma tsum_int_eq_zero_add_neg_add_pos {f : ℤ → ℝ} (hf : Summable f) :
    ∑' k : ℤ, f k =
      f 0 + (∑' n : ℕ, f (-(n + 1 : ℤ))) + (∑' n : ℕ, f (n + 1 : ℤ)) := by
  have hnat : Summable (fun n : ℕ ↦ f (n : ℤ)) := hf.comp_injective Nat.cast_injective
  have hneg : Summable (fun n : ℕ ↦ f (-(n + 1 : ℤ))) :=
    hf.comp_injective fun _ _ h ↦ by omega
  rw [tsum_of_nat_of_neg_add_one hnat hneg]
  have h0 : (∑' n : ℕ, f (n : ℤ)) = f 0 + ∑' n : ℕ, f (n + 1 : ℤ) := by
    simpa [Nat.cast_add, Nat.cast_one] using hnat.tsum_eq_zero_add
  rw [h0]
  ring

/-! ### Homogeneous Degree $-1$ Nonnegative Kernels and Constant $C_{r,\alpha}$ -/

/-- Predicate that $K : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is nonnegative on
$(0, \infty) \times (0, \infty)$ and homogeneous of degree $-1$, i.e.,
$K(\xi u, \xi v) = \xi^{-1} K(u, v)$ for all $\xi, u, v > 0$. -/
@[expose] def IsHardyHilbertKernel (K : ℝ → ℝ → ℝ) : Prop :=
  (∀ u > 0, ∀ v > 0, 0 ≤ K u v) ∧
    (∀ ξ > 0, ∀ u > 0, ∀ v > 0, K (ξ * u) (ξ * v) = ξ⁻¹ * K u v)

theorem isHardyHilbertKernel_def (K : ℝ → ℝ → ℝ) :
    IsHardyHilbertKernel K =
      ((∀ u > 0, ∀ v > 0, 0 ≤ K u v) ∧
        (∀ ξ > 0, ∀ u > 0, ∀ v > 0, K (ξ * u) (ξ * v) = ξ⁻¹ * K u v)) := rfl

@[simp, grind =]
theorem isHardyHilbertKernel_iff {K : ℝ → ℝ → ℝ} :
    IsHardyHilbertKernel K ↔
      (∀ u > 0, ∀ v > 0, 0 ≤ K u v) ∧
        (∀ ξ > 0, ∀ u > 0, ∀ v > 0, K (ξ * u) (ξ * v) = ξ⁻¹ * K u v) := Iff.rfl

/-- Pointwise nonnegativity of a Hardy--Hilbert kernel on $(0, \infty) \times (0, \infty)$. -/
theorem IsHardyHilbertKernel.nonneg {K : ℝ → ℝ → ℝ} (hK : IsHardyHilbertKernel K)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 ≤ K u v :=
  hK.1 u hu v hv

/-- Degree-$(-1)$ homogeneity of a Hardy--Hilbert kernel on $(0, \infty) \times (0, \infty)$. -/
theorem IsHardyHilbertKernel.map_mul {K : ℝ → ℝ → ℝ} (hK : IsHardyHilbertKernel K)
    {ξ u v : ℝ} (hξ : 0 < ξ) (hu : 0 < u) (hv : 0 < v) :
    K (ξ * u) (ξ * v) = ξ⁻¹ * K u v :=
  hK.2 ξ hξ u hu v hv

/-- Scaling reduction $K(u, v) = u^{-1} K(1, v / u)$ for $u, v > 0$. -/
theorem IsHardyHilbertKernel.apply_eq_inv_mul {K : ℝ → ℝ → ℝ} (hK : IsHardyHilbertKernel K)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    K u v = u⁻¹ * K 1 (v / u) := by
  have heq := hK.map_mul hu zero_lt_one (div_pos hv hu)
  rwa [mul_one, mul_div_cancel₀ v hu.ne'] at heq

/-- The $k$-th series term $K(1, p^k) p^{-k(1/r + \alpha - 1)}$ in the Hardy--Hilbert constant. -/
@[expose] noncomputable def hardyHilbertSeriesTerm (p : ℕ) (K : ℝ → ℝ → ℝ) (r α : ℝ)
    (k : ℤ) : ℝ :=
  K 1 ((p : ℝ) ^ k) * (p : ℝ) ^ (-(k : ℝ) * (1 / r + α - 1))

theorem hardyHilbertSeriesTerm_def (p : ℕ) (K : ℝ → ℝ → ℝ) (r α : ℝ) (k : ℤ) :
    hardyHilbertSeriesTerm p K r α k =
      K 1 ((p : ℝ) ^ k) * (p : ℝ) ^ (-(k : ℝ) * (1 / r + α - 1)) := rfl

/-- Every series term `hardyHilbertSeriesTerm p K r α k` is nonnegative when $K$ is a
Hardy--Hilbert kernel. -/
theorem hardyHilbertSeriesTerm_nonneg (p : ℕ) [Fact p.Prime] {K : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K) (r α : ℝ) (k : ℤ) :
    0 ≤ hardyHilbertSeriesTerm p K r α k := by
  rw [hardyHilbertSeriesTerm_def]
  exact mul_nonneg (hK.nonneg zero_lt_one (zpow_pos (prime_pos p) k))
    (Real.rpow_nonneg (prime_pos p).le _)

/-- Summability predicate $\sum_{k \in \mathbb{Z}} K(1, p^k) p^{-k(1/r + \alpha - 1)} < \infty$
for a Hardy--Hilbert kernel. -/
@[expose] def SummableHardyHilbertKernel (p : ℕ) (K : ℝ → ℝ → ℝ) (r α : ℝ) : Prop :=
  Summable (hardyHilbertSeriesTerm p K r α)

theorem summableHardyHilbertKernel_def (p : ℕ) (K : ℝ → ℝ → ℝ) (r α : ℝ) :
    SummableHardyHilbertKernel p K r α = Summable (hardyHilbertSeriesTerm p K r α) := rfl

@[simp, grind =]
theorem summableHardyHilbertKernel_iff {p : ℕ} {K : ℝ → ℝ → ℝ} {r α : ℝ} :
    SummableHardyHilbertKernel p K r α ↔ Summable (hardyHilbertSeriesTerm p K r α) := Iff.rfl

/-- Real-valued Hardy--Hilbert constant
$C_{r,\alpha} = 2(1 - p^{-1}) \sum_{k \in \mathbb{Z}} K(1, p^k) p^{-k(1/r + \alpha - 1)}$. -/
@[expose] noncomputable def hardyHilbertConst (p : ℕ) (K : ℝ → ℝ → ℝ) (r α : ℝ) : ℝ :=
  2 * (1 - (p : ℝ)⁻¹) * ∑' k : ℤ, hardyHilbertSeriesTerm p K r α k

theorem hardyHilbertConst_def (p : ℕ) (K : ℝ → ℝ → ℝ) (r α : ℝ) :
    hardyHilbertConst p K r α =
      2 * (1 - (p : ℝ)⁻¹) * ∑' k : ℤ, hardyHilbertSeriesTerm p K r α k := rfl

/-- Nonnegativity of `hardyHilbertConst` for any Hardy--Hilbert kernel. -/
theorem hardyHilbertConst_nonneg (p : ℕ) [Fact p.Prime] {K : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K) (r α : ℝ) :
    0 ≤ hardyHilbertConst p K r α := by
  rw [hardyHilbertConst_def]
  exact mul_nonneg (two_mul_one_sub_prime_inv_pos p).le
    (tsum_nonneg (hardyHilbertSeriesTerm_nonneg p hK r α))

/-- Extended `ℝ≥0∞`-valued Hardy--Hilbert constant
$2(1 - p^{-1}) \sum_{k \in \mathbb{Z}} K(1, p^k) p^{-k(1/r + \alpha - 1)} \in [0, \infty]$. -/
@[expose] noncomputable def eHardyHilbertConst (p : ℕ) (K : ℝ → ℝ → ℝ) (r α : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * (1 - (p : ℝ)⁻¹)) *
    ∑' k : ℤ, ENNReal.ofReal (hardyHilbertSeriesTerm p K r α k)

theorem eHardyHilbertConst_def (p : ℕ) (K : ℝ → ℝ → ℝ) (r α : ℝ) :
    eHardyHilbertConst p K r α =
      ENNReal.ofReal (2 * (1 - (p : ℝ)⁻¹)) *
        ∑' k : ℤ, ENNReal.ofReal (hardyHilbertSeriesTerm p K r α k) := rfl

/-- Finiteness of `eHardyHilbertConst` is equivalent to `SummableHardyHilbertKernel` for any
Hardy--Hilbert kernel. -/
theorem eHardyHilbertConst_lt_top_iff_summable (p : ℕ) [Fact p.Prime] {K : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K) (r α : ℝ) :
    eHardyHilbertConst p K r α < ⊤ ↔ SummableHardyHilbertKernel p K r α := by
  rw [eHardyHilbertConst_def, summableHardyHilbertKernel_def]
  have hc_pos : 0 < 2 * (1 - (p : ℝ)⁻¹) := two_mul_one_sub_prime_inv_pos p
  have hc0 : ENNReal.ofReal (2 * (1 - (p : ℝ)⁻¹)) ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hctop : ENNReal.ofReal (2 * (1 - (p : ℝ)⁻¹)) < ⊤ := ENNReal.ofReal_lt_top
  let g : ℤ → ℝ≥0 := fun k ↦
    ⟨hardyHilbertSeriesTerm p K r α k, hardyHilbertSeriesTerm_nonneg p hK r α k⟩
  have hg_coe (k : ℤ) :
      ENNReal.ofReal (hardyHilbertSeriesTerm p K r α k) = (g k : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal (hardyHilbertSeriesTerm_nonneg p hK r α k)
  simp_rw [hg_coe]
  rw [ENNReal.mul_lt_top_iff]
  have hsum_iff : (∑' k : ℤ, (g k : ℝ≥0∞)) < ⊤ ↔ Summable g := by
    rw [lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable]
  have hg_real : Summable (hardyHilbertSeriesTerm p K r α) ↔ Summable g :=
    NNReal.summable_coe (f := g)
  rw [hg_real, ← hsum_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨hctop, h⟩⟩
  rcases h with ⟨_, hlt⟩ | h0 | h0
  · exact hlt
  · exact absurd h0 hc0
  · rw [h0]; exact ENNReal.zero_lt_top

/-- Coercion of `hardyHilbertConst` to `ℝ≥0∞` under `SummableHardyHilbertKernel`. -/
theorem eHardyHilbertConst_eq_ofReal (p : ℕ) [Fact p.Prime] {K : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K) {r α : ℝ} (hsum : SummableHardyHilbertKernel p K r α) :
    eHardyHilbertConst p K r α = ENNReal.ofReal (hardyHilbertConst p K r α) := by
  rw [eHardyHilbertConst_def, hardyHilbertConst_def,
    ENNReal.ofReal_mul (two_mul_one_sub_prime_inv_pos p).le,
    ENNReal.ofReal_tsum_of_nonneg (hardyHilbertSeriesTerm_nonneg p hK r α) hsum]

/-- `toReal` of `eHardyHilbertConst` equals `hardyHilbertConst` for every Hardy--Hilbert kernel. -/
theorem toReal_eHardyHilbertConst (p : ℕ) [Fact p.Prime] {K : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K) (r α : ℝ) :
    (eHardyHilbertConst p K r α).toReal = hardyHilbertConst p K r α := by
  by_cases hsum : SummableHardyHilbertKernel p K r α
  · rw [eHardyHilbertConst_eq_ofReal p hK hsum,
      ENNReal.toReal_ofReal (hardyHilbertConst_nonneg p hK r α)]
  · have htop : eHardyHilbertConst p K r α = ⊤ := by
      rw [← not_lt_top_iff, eHardyHilbertConst_lt_top_iff_summable p hK r α]
      exact hsum
    have hnot : ¬ Summable (hardyHilbertSeriesTerm p K r α) := hsum
    rw [htop, ENNReal.toReal_top, hardyHilbertConst_def, tsum_eq_zero_of_not_summable hnot,
      mul_zero]

/-! ### Punctured $p$-Adic Kernel Slices and Central Morrey Membership -/

/-- Punctured $p$-adic kernel slice $y \mapsto K(\|x\|_p, \|y\|_p)$ (extended by $0$ at $y = 0$) as
a complex-valued function on $\mathbb{Q}_p$ for fixed $x \in \mathbb{Q}_p^*$. -/
@[expose] noncomputable def kernelSlice (p : ℕ) [Fact p.Prime] (K : ℝ → ℝ → ℝ)
    (x : PuncturedPadic p) (y : ℚ_[p]) : ℂ :=
  by classical exact if y = 0 then 0 else (K ‖x.1‖ ‖y‖ : ℂ)

theorem kernelSlice_def (p : ℕ) [Fact p.Prime] (K : ℝ → ℝ → ℝ)
    (x : PuncturedPadic p) (y : ℚ_[p]) :
    kernelSlice p K x y = by classical exact if y = 0 then 0 else (K ‖x.1‖ ‖y‖ : ℂ) := rfl

@[simp, grind =]
theorem kernelSlice_zero (p : ℕ) [Fact p.Prime] (K : ℝ → ℝ → ℝ) (x : PuncturedPadic p) :
    kernelSlice p K x 0 = 0 := by
  simp [kernelSlice_def]

@[simp, grind =]
theorem kernelSlice_of_ne_zero (p : ℕ) [Fact p.Prime] (K : ℝ → ℝ → ℝ)
    (x : PuncturedPadic p) {y : ℚ_[p]} (hy : y ≠ 0) :
    kernelSlice p K x y = (K ‖x.1‖ ‖y‖ : ℂ) := by
  simp [kernelSlice_def, hy]

/-- Borel measurability of `kernelSlice p K x` on $\mathbb{Q}_p$ for every arbitrary function
$K : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ (with no measurability hypothesis on $K$), because
`kernelSlice p K x` is constant on each clopen central sphere $S^j$ and vanishes at $0$. -/
theorem measurable_kernelSlice (p : ℕ) [Fact p.Prime] (K : ℝ → ℝ → ℝ) (x : PuncturedPadic p) :
    Measurable (kernelSlice p K x) := by
  intro U _
  have hsplit : kernelSlice p K x ⁻¹' U =
      (kernelSlice p K x ⁻¹' U ∩ {0}) ∪ (kernelSlice p K x ⁻¹' U ∩ {0}ᶜ) :=
    (inter_union_compl _ _).symm
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · by_cases h0 : (0 : ℂ) ∈ U
    · have heq : kernelSlice p K x ⁻¹' U ∩ {0} = {0} := by
        ext z; simp [h0]
      rw [heq]; exact measurableSet_singleton 0
    · have heq : kernelSlice p K x ⁻¹' U ∩ {0} = ∅ := by
        ext z; simp [h0]
      rw [heq]; exact MeasurableSet.empty
  · refine IsOpen.measurableSet ?_
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨hyU, hy0⟩
    have hy_ne : y ≠ 0 := hy0
    refine ⟨centralSphere p (-y.valuation), ?_, isOpen_centralSphere p (-y.valuation),
      (mem_centralSphere_iff p).mpr (Padic.norm_eq_zpow_neg_valuation hy_ne)⟩
    intro z hz
    have hnz : ‖z‖ = (p : ℝ) ^ (-y.valuation) := (mem_centralSphere_iff p).mp hz
    have hz_ne : z ≠ 0 := by
      intro hz0; rw [hz0, norm_zero] at hnz
      exact (zpow_pos (prime_pos p) _).ne hnz
    have hnorm_eq : ‖z‖ = ‖y‖ := hnz.trans (Padic.norm_eq_zpow_neg_valuation hy_ne).symm
    refine ⟨?_, hz_ne⟩
    change kernelSlice p K x z ∈ U
    rw [kernelSlice_of_ne_zero p K x hz_ne, hnorm_eq, ← kernelSlice_of_ne_zero p K x hy_ne]
    exact hyU

/-- Almost-everywhere strong measurability of `kernelSlice p K x` with respect to `padicHaar p`. -/
theorem aestronglyMeasurable_kernelSlice (p : ℕ) [Fact p.Prime] (K : ℝ → ℝ → ℝ)
    (x : PuncturedPadic p) :
    AEStronglyMeasurable (kernelSlice p K x) (padicHaar p) :=
  (measurable_kernelSlice p K x).aestronglyMeasurable

private lemma centralBall_eq_zero_union_spheres (p : ℕ) [Fact p.Prime] (j : ℤ) :
    centralBall p j = {0} ∪ ⋃ n : ℕ, centralSphere p (j - (n : ℤ)) := by
  ext y
  simp only [mem_centralBall_iff, mem_union, mem_singleton_iff, mem_iUnion, mem_centralSphere_iff]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · rcases eq_or_ne y 0 with rfl | hy0
    · exact Or.inl rfl
    · right
      have hny : ‖y‖ = (p : ℝ) ^ (-y.valuation) := Padic.norm_eq_zpow_neg_valuation hy0
      rw [hny] at hy
      have hle : -y.valuation ≤ j :=
        (zpow_le_zpow_iff_right₀ (one_lt_prime_real p)).mp hy
      refine ⟨(j - (-y.valuation)).toNat, ?_⟩
      have hsub : j - (((j - (-y.valuation)).toNat : ℕ) : ℤ) = -y.valuation := by omega
      rw [hsub, hny]
  · rintro (rfl | ⟨n, hn⟩)
    · rw [norm_zero]; exact zpow_nonneg (prime_pos p).le j
    · rw [hn]
      exact zpow_le_zpow_right₀ (one_lt_prime_real p).le (by omega)

private lemma tsum_rpow_one_div_le {u : ℕ → ℝ≥0∞} {q : ℝ} (hq : 1 ≤ q) :
    (∑' n : ℕ, u n) ^ (1 / q) ≤ ∑' n : ℕ, (u n) ^ (1 / q) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have h1q_pos : 0 < 1 / q := one_div_pos.mpr hq_pos
  set S : ℝ≥0∞ := ∑' n : ℕ, (u n) ^ (1 / q)
  rcases eq_or_ne S ⊤ with hStop | hStop
  · rw [hStop]; exact le_top
  rcases eq_or_ne S 0 with hS0 | hS0
  · have hu0 (n : ℕ) : u n = 0 := by
      have hn0 : (u n) ^ (1 / q) = 0 := tsum_eq_zero_iff.mp hS0 n
      calc u n = (u n) ^ ((1 / q) * q) := by
            rw [one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
        _ = ((u n) ^ (1 / q)) ^ q := ENNReal.rpow_mul (u n) (1 / q) q
        _ = 0 := by rw [hn0, ENNReal.zero_rpow_of_pos hq_pos]
    simp_rw [hu0]
    rw [tsum_eq_zero_iff.mpr fun _ ↦ rfl, ENNReal.zero_rpow_of_pos h1q_pos]
    exact zero_le
  have hterm_le (n : ℕ) : u n ≤ S ^ (q - 1) * (u n) ^ (1 / q) := by
    set a : ℝ≥0∞ := (u n) ^ (1 / q)
    have ha_le : a ≤ S := le_tsum (fun m ↦ (u m) ^ (1 / q)) n
    have ha_top : a ≠ ⊤ := ne_top_of_le_ne_top hStop ha_le
    have hu_eq : u n = a ^ q := by
      dsimp only [a]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    rw [hu_eq]
    rcases eq_or_ne a 0 with ha0 | ha0
    · rw [ha0, ENNReal.zero_rpow_of_pos hq_pos, mul_zero]
    · calc a ^ q = a ^ ((q - 1) + 1) := by rw [sub_add_cancel]
        _ = a ^ (q - 1) * a := by rw [ENNReal.rpow_add (q - 1) 1 ha0 ha_top, ENNReal.rpow_one]
        _ ≤ S ^ (q - 1) * a :=
          mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow ha_le (sub_nonneg.mpr hq)) zero_le
  have hsum_le : ∑' n : ℕ, u n ≤ S ^ q := by
    calc ∑' n : ℕ, u n ≤ ∑' n : ℕ, (S ^ (q - 1) * (u n) ^ (1 / q)) :=
          tsum_le_tsum hterm_le
      _ = S ^ (q - 1) * S := ENNReal.tsum_mul_left
      _ = S ^ ((q - 1) + 1) := by
          rw [ENNReal.rpow_add (q - 1) 1 hS0 hStop, ENNReal.rpow_one]
      _ = S ^ q := by rw [sub_add_cancel]
  calc (∑' n : ℕ, u n) ^ (1 / q) ≤ (S ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hsum_le h1q_pos.le
    _ = S ^ (q * (1 / q)) := (ENNReal.rpow_mul S q (1 / q)).symm
    _ = S := by rw [mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]

/-- Quantitative central Morrey seminorm estimate for the punctured $p$-adic kernel slice
`kernelSlice p K x` in $M_{r',\alpha}(\mathbb{Q}_p)$ for Hölder-conjugate exponents $(r, r')$ and
$\alpha \ge 0$. -/
theorem eCentralMorreyNorm_kernelSlice_le (p : ℕ) [Fact p.Prime] {r r' α : ℝ}
    (hr : r.HolderConjugate r') (hα : 0 ≤ α) {K : ℝ → ℝ → ℝ} (hK : IsHardyHilbertKernel K)
    (x : PuncturedPadic p) :
    eCentralMorreyNorm p r' α (kernelSlice p K x) ≤
      ENNReal.ofReal (‖x.1‖ ^ (-(1 / r + α)) * (1 - (p : ℝ)⁻¹) ^ (1 / r')) *
        ∑' k : ℤ, ENNReal.ofReal (hardyHilbertSeriesTerm p K r α k) := by
  have hp0 : (0 : ℝ) < p := prime_pos p
  have hp1 : (1 : ℝ) < p := one_lt_prime_real p
  have hr'_pos : 0 < r' := hr.symm.pos
  have hr'_ge1 : 1 ≤ r' := hr.symm.lt.le
  have hr'0 : ENNReal.ofReal r' ≠ 0 := (ENNReal.ofReal_pos.mpr hr'_pos).ne'
  have hr'_top : ENNReal.ofReal r' ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1r' : 1 / r' = 1 - 1 / r := by
    simpa [one_div] using hr.one_sub_inv.symm
  set m : ℤ := -x.1.valuation
  have hnx : ‖x.1‖ = (p : ℝ) ^ m := Padic.norm_eq_zpow_neg_valuation x.2
  have hnx_rpow : ‖x.1‖ = (p : ℝ) ^ (m : ℝ) := by rw [hnx, Real.rpow_intCast]
  have h1sub_pos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
  have h1sub_enn : (1 - (p : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 - (p : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_inv_of_pos hp0, ENNReal.ofReal_natCast]
  have hzpow_enn (l : ℤ) : (p : ℝ≥0∞) ^ l = ENNReal.ofReal ((p : ℝ) ^ (l : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_pos hp0, ENNReal.ofReal_natCast, ENNReal.rpow_intCast]
  set C₀ : ℝ≥0∞ := ENNReal.ofReal (‖x.1‖ ^ (-(1 / r + α)) * (1 - (p : ℝ)⁻¹) ^ (1 / r'))
  rw [eCentralMorreyNorm_def]
  refine iSup_le fun j ↦ ?_
  have heLp : eLpNorm (kernelSlice p K x) (ENNReal.ofReal r')
        ((padicHaar p).restrict (centralBall p j)) =
      (∫⁻ y in centralBall p j, ‖kernelSlice p K x y‖ₑ ^ r' ∂(padicHaar p)) ^ (1 / r') := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr'0 hr'_top
      (aestronglyMeasurable_kernelSlice p K x).restrict, ENNReal.toReal_ofReal hr'_pos.le]
  rw [heLp]
  set S_union : Set ℚ_[p] := ⋃ n : ℕ, centralSphere p (j - (n : ℤ))
  have hdisj_zero : Disjoint ({0} : Set ℚ_[p]) S_union := by
    rw [Set.disjoint_singleton_left, mem_iUnion]
    rintro ⟨n, hn⟩
    rw [mem_centralSphere_iff, norm_zero] at hn
    exact (zpow_pos hp0 _).ne hn
  have hmeas_union : MeasurableSet S_union :=
    MeasurableSet.iUnion fun n ↦ measurableSet_centralSphere p (j - (n : ℤ))
  have hdisj_spheres :
      Pairwise (Function.onFun Disjoint fun n : ℕ ↦ centralSphere p (j - (n : ℤ))) :=
    fun a b hab ↦ pairwiseDisjoint_centralSphere p (by omega)
  have hlint_ball : ∫⁻ y in centralBall p j, ‖kernelSlice p K x y‖ₑ ^ r' ∂(padicHaar p) =
      ∑' n : ℕ, ∫⁻ y in centralSphere p (j - (n : ℤ)),
        ‖kernelSlice p K x y‖ₑ ^ r' ∂(padicHaar p) := by
    rw [centralBall_eq_zero_union_spheres p j,
      lintegral_union hmeas_union hdisj_zero,
      setLIntegral_measure_zero _ _ (padicHaar_singleton p 0), zero_add,
      lintegral_iUnion (fun n : ℕ ↦ measurableSet_centralSphere p (j - (n : ℤ))) hdisj_spheres]
  rw [hlint_ball]
  set u : ℕ → ℝ≥0∞ := fun n ↦
    ∫⁻ y in centralSphere p (j - (n : ℤ)), ‖kernelSlice p K x y‖ₑ ^ r' ∂(padicHaar p)
  have hconc : (padicHaar p (centralBall p j)) ^ (-α) * (∑' n : ℕ, u n) ^ (1 / r') ≤
      ∑' n : ℕ, (padicHaar p (centralBall p j)) ^ (-α) * (u n) ^ (1 / r') := by
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (tsum_rpow_one_div_le hr'_ge1) zero_le
  refine hconc.trans ?_
  have hshell_le (n : ℕ) :
      (padicHaar p (centralBall p j)) ^ (-α) * (u n) ^ (1 / r') ≤
        C₀ * ENNReal.ofReal (hardyHilbertSeriesTerm p K r α (j - (n : ℤ) - m)) := by
    set i : ℤ := j - (n : ℤ)
    set k : ℤ := i - m
    set c_ik : ℝ := (p : ℝ) ^ (-(m : ℝ)) * K 1 ((p : ℝ) ^ k)
    have hc_ik_nonneg : 0 ≤ c_ik :=
      mul_nonneg (Real.rpow_nonneg hp0.le _) (hK.nonneg zero_lt_one (zpow_pos hp0 k))
    have hconst_on_sphere : ∀ y ∈ centralSphere p i,
        ‖kernelSlice p K x y‖ₑ ^ r' = (ENNReal.ofReal c_ik) ^ r' := by
      intro y hy
      have hny : ‖y‖ = (p : ℝ) ^ i := (mem_centralSphere_iff p).mp hy
      have hy0 : y ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hny
        exact (zpow_pos hp0 i).ne hny
      have hval : K ‖x.1‖ ‖y‖ = c_ik := by
        rw [hK.apply_eq_inv_mul (norm_pos_iff.mpr x.2) (norm_pos_iff.mpr hy0),
          hnx, hny, ← zpow_neg, ← zpow_sub₀ hp0.ne', ← Real.rpow_intCast (p : ℝ) (-m),
          Int.cast_neg]
      rw [kernelSlice_of_ne_zero p K x hy0, ← ofReal_norm, Complex.norm_real, hval,
        Real.norm_of_nonneg hc_ik_nonneg]
    have hu_eq : u n = (ENNReal.ofReal c_ik) ^ r' * padicHaar p (centralSphere p i) := by
      dsimp only [u]
      rw [setLIntegral_congr_fun (measurableSet_centralSphere p i) hconst_on_sphere,
        setLIntegral_const]
    have hu_rpow : (u n) ^ (1 / r') =
        ENNReal.ofReal c_ik * (padicHaar p (centralSphere p i)) ^ (1 / r') := by
      rw [hu_eq, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr'_pos.le),
        ← ENNReal.rpow_mul, mul_one_div_cancel hr'_pos.ne', ENNReal.rpow_one]
    rw [hu_rpow, padicHaar_centralBall, hzpow_enn j,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hp0 (j : ℝ)),
      ← Real.rpow_mul hp0.le,
      padicHaar_centralSphere, hzpow_enn i, h1sub_enn,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hp0.le (i : ℝ)),
      ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hp0 (i : ℝ)) h1sub_pos),
      Real.mul_rpow (Real.rpow_nonneg hp0.le (i : ℝ)) h1sub_pos.le,
      ← Real.rpow_mul hp0.le,
      ← ENNReal.ofReal_mul hc_ik_nonneg,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hp0.le _)]
    dsimp only [C₀]
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg x.1) _)
      (Real.rpow_nonneg h1sub_pos.le _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hnx_rpow, ← Real.rpow_mul hp0.le, hardyHilbertSeriesTerm_def]
    dsimp only [c_ik]
    have hexp_eq :
        (p : ℝ) ^ ((j : ℝ) * (-α)) *
            (((p : ℝ) ^ (-(m : ℝ)) * K 1 ((p : ℝ) ^ k)) *
              ((p : ℝ) ^ ((i : ℝ) * (1 / r')) * (1 - (p : ℝ)⁻¹) ^ (1 / r'))) =
          ((p : ℝ) ^ (-(n : ℝ) * α)) *
            (((p : ℝ) ^ ((m : ℝ) * -(1 / r + α)) * (1 - (p : ℝ)⁻¹) ^ (1 / r')) *
              (K 1 ((p : ℝ) ^ k) * (p : ℝ) ^ (-(k : ℝ) * (1 / r + α - 1)))) := by
      have hi_cast : (i : ℝ) = (k : ℝ) + (m : ℝ) := by
        dsimp only [k]; push_cast; ring
      have hj_cast : (j : ℝ) = (k : ℝ) + (n : ℝ) + (m : ℝ) := by
        dsimp only [k, i]; push_cast; ring
      have hp_combine :
          (p : ℝ) ^ ((j : ℝ) * (-α)) * (p : ℝ) ^ (-(m : ℝ)) *
              (p : ℝ) ^ ((i : ℝ) * (1 / r')) =
            (p : ℝ) ^ (-(n : ℝ) * α) * (p : ℝ) ^ ((m : ℝ) * -(1 / r + α)) *
              (p : ℝ) ^ (-(k : ℝ) * (1 / r + α - 1)) := by
        rw [← Real.rpow_add hp0, ← Real.rpow_add hp0, ← Real.rpow_add hp0, ← Real.rpow_add hp0]
        congr 1
        rw [hj_cast, hi_cast, h1r']
        ring
      calc (p : ℝ) ^ ((j : ℝ) * (-α)) *
              (((p : ℝ) ^ (-(m : ℝ)) * K 1 ((p : ℝ) ^ k)) *
                ((p : ℝ) ^ ((i : ℝ) * (1 / r')) * (1 - (p : ℝ)⁻¹) ^ (1 / r')))
        _ = ((p : ℝ) ^ ((j : ℝ) * (-α)) * (p : ℝ) ^ (-(m : ℝ)) *
              (p : ℝ) ^ ((i : ℝ) * (1 / r'))) *
              ((1 - (p : ℝ)⁻¹) ^ (1 / r') * K 1 ((p : ℝ) ^ k)) := by ring
        _ = ((p : ℝ) ^ (-(n : ℝ) * α) * (p : ℝ) ^ ((m : ℝ) * -(1 / r + α)) *
              (p : ℝ) ^ (-(k : ℝ) * (1 / r + α - 1))) *
              ((1 - (p : ℝ)⁻¹) ^ (1 / r') * K 1 ((p : ℝ) ^ k)) := by rw [hp_combine]
        _ = ((p : ℝ) ^ (-(n : ℝ) * α)) *
              (((p : ℝ) ^ ((m : ℝ) * -(1 / r + α)) * (1 - (p : ℝ)⁻¹) ^ (1 / r')) *
                (K 1 ((p : ℝ) ^ k) * (p : ℝ) ^ (-(k : ℝ) * (1 / r + α - 1)))) := by ring
    rw [hexp_eq]
    have hna_le : (p : ℝ) ^ (-(n : ℝ) * α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hp1.le
        (by have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith)
    have hrhs_nonneg :
        0 ≤ ((p : ℝ) ^ ((m : ℝ) * -(1 / r + α)) * (1 - (p : ℝ)⁻¹) ^ (1 / r')) *
            (K 1 ((p : ℝ) ^ k) * (p : ℝ) ^ (-(k : ℝ) * (1 / r + α - 1))) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hp0.le _) (Real.rpow_nonneg h1sub_pos.le _))
        (hardyHilbertSeriesTerm_nonneg p hK r α k)
    exact mul_le_of_le_one_left hrhs_nonneg hna_le
  calc ∑' n : ℕ, (padicHaar p (centralBall p j)) ^ (-α) * (u n) ^ (1 / r')
    _ ≤ ∑' n : ℕ, C₀ * ENNReal.ofReal (hardyHilbertSeriesTerm p K r α (j - (n : ℤ) - m)) :=
        tsum_le_tsum hshell_le
    _ = C₀ * ∑' n : ℕ, ENNReal.ofReal (hardyHilbertSeriesTerm p K r α (j - (n : ℤ) - m)) :=
        ENNReal.tsum_mul_left
    _ ≤ C₀ * ∑' k : ℤ, ENNReal.ofReal (hardyHilbertSeriesTerm p K r α k) := by
        have hinj : Function.Injective (fun n : ℕ ↦ j - (n : ℤ) - m) := fun _ _ h ↦ by
          dsimp only at h; omega
        exact mul_le_mul_of_nonneg_left
          (tsum_comp_le_tsum_of_injective hinj
            (fun k : ℤ ↦ ENNReal.ofReal (hardyHilbertSeriesTerm p K r α k)))
          zero_le

/-- **Central Morrey membership of punctured kernel slices:** for Hölder-conjugate exponents
$(r, r')$, $\alpha \ge 0$, and any summable Hardy--Hilbert kernel $K$, the slice
`kernelSlice p K x` belongs to $M_{r',\alpha}(\mathbb{Q}_p)$ for every $x \in \mathbb{Q}_p^*$. -/
theorem memCentralMorrey_kernelSlice (p : ℕ) [Fact p.Prime] {r r' α : ℝ}
    (hr : r.HolderConjugate r') (hα : 0 ≤ α) {K : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K) (hsum : SummableHardyHilbertKernel p K r α)
    (x : PuncturedPadic p) :
    MemCentralMorrey p r' α (kernelSlice p K x) := by
  refine ⟨aestronglyMeasurable_kernelSlice p K x, ?_⟩
  refine (eCentralMorreyNorm_kernelSlice_le p hr hα hK x).trans_lt ?_
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have heH := (eHardyHilbertConst_lt_top_iff_summable p hK r α).mpr hsum
  rw [eHardyHilbertConst_def] at heH
  have hc0 : ENNReal.ofReal (2 * (1 - (p : ℝ)⁻¹)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (two_mul_one_sub_prime_inv_pos p)).ne'
  by_contra htop
  rw [not_lt_top_iff] at htop
  rw [htop, ENNReal.mul_top hc0] at heH
  exact lt_irrefl ⊤ heH

/-! ### Classical Kernels: Hilbert, Hardy, Generalized Pólya, and Hardy--Littlewood--Pólya -/

private lemma summable_prime_rpow_of_neg (p : ℕ) [Fact p.Prime] {c : ℝ} (hc : c < 0) :
    Summable (fun k : ℕ ↦ (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * c)) := by
  have hp0 : (0 : ℝ) < p := prime_pos p
  have hr_nonneg : 0 ≤ (p : ℝ) ^ c := Real.rpow_nonneg hp0.le c
  have hr_lt : (p : ℝ) ^ c < 1 := Real.rpow_lt_one_of_one_lt_of_neg (one_lt_prime_real p) hc
  have hgeom : Summable (fun k : ℕ ↦ ((p : ℝ) ^ c) ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr_nonneg hr_lt)
  have heq : (fun k : ℕ ↦ (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * c)) =
      fun k : ℕ ↦ ((p : ℝ) ^ c) ^ (k + 1) := by
    ext k
    rw [← Real.rpow_natCast ((p : ℝ) ^ c) (k + 1), ← Real.rpow_mul hp0.le, mul_comm]
  rwa [heq]

/-- The Hilbert kernel $K(u, v) = \frac{1}{u + v}$. -/
@[expose] noncomputable def hilbertKernel (u v : ℝ) : ℝ := 1 / (u + v)

theorem hilbertKernel_def (u v : ℝ) : hilbertKernel u v = 1 / (u + v) := rfl

/-- The Hilbert kernel is nonnegative and homogeneous of degree $-1$ on $(0, \infty)^2$. -/
theorem isHardyHilbertKernel_hilbertKernel : IsHardyHilbertKernel hilbertKernel := by
  rw [isHardyHilbertKernel_iff]
  refine ⟨fun u hu v hv ↦ by rw [hilbertKernel_def]; positivity,
    fun ξ hξ u hu v hv ↦ ?_⟩
  rw [hilbertKernel_def, hilbertKernel_def]
  have hξ0 : ξ ≠ 0 := hξ.ne'
  have huv0 : u + v ≠ 0 := (add_pos hu hv).ne'
  field_simp

private lemma hilbert_pos_tail_summable (p : ℕ) [Fact p.Prime] {r α : ℝ} (h0 : 0 < 1 / r + α) :
    Summable (fun k : ℕ ↦ hardyHilbertSeriesTerm p hilbertKernel r α (k + 1 : ℤ)) := by
  have hp0 : (0 : ℝ) < p := prime_pos p
  refine Summable.of_nonneg_of_le
    (fun k ↦ hardyHilbertSeriesTerm_nonneg p isHardyHilbertKernel_hilbertKernel r α (k + 1 : ℤ))
    (fun k ↦ ?_)
    (summable_prime_rpow_of_neg p (neg_lt_zero.mpr h0))
  rw [hardyHilbertSeriesTerm_def, hilbertKernel_def]
  have hpk_pos : 0 < (p : ℝ) ^ (k + 1 : ℤ) := zpow_pos hp0 _
  have hden : 1 / (1 + (p : ℝ) ^ (k + 1 : ℤ)) ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
    have hle1 : (p : ℝ) ^ (k + 1 : ℤ) ≤ 1 + (p : ℝ) ^ (k + 1 : ℤ) := by linarith
    calc 1 / (1 + (p : ℝ) ^ (k + 1 : ℤ))
      _ ≤ 1 / ((p : ℝ) ^ (k + 1 : ℤ)) := one_div_le_one_div_of_le hpk_pos hle1
      _ = (p : ℝ) ^ (-(k + 1 : ℤ)) := by rw [one_div, zpow_neg]
      _ = (p : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_intCast]; push_cast; rfl
  have hcast : -((k + 1 : ℤ) : ℝ) = -((k + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast]
  calc 1 / (1 + (p : ℝ) ^ (k + 1 : ℤ)) * (p : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * (1 / r + α - 1))
    _ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) * (p : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * (1 / r + α - 1)) :=
        mul_le_mul_of_nonneg_right hden (Real.rpow_nonneg hp0.le _)
    _ = (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * -(1 / r + α)) := by
        rw [← Real.rpow_add hp0]; congr 1; ring

private lemma hilbert_neg_tail_eq (p : ℕ) [Fact p.Prime] (r α : ℝ) (k : ℕ) :
    hardyHilbertSeriesTerm p hilbertKernel r α (-(k + 1 : ℤ)) =
      (1 / (1 + (p : ℝ) ^ (k + 1))) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / r + α)) := by
  have hp0 : (0 : ℝ) < p := prime_pos p
  rw [hardyHilbertSeriesTerm_def, hilbertKernel_def]
  have hzpow : (p : ℝ) ^ (-(k + 1 : ℤ)) = ((p : ℝ) ^ (k + 1))⁻¹ := by
    have h1 : (-(k + 1 : ℤ)) = -(((k + 1 : ℕ) : ℤ)) := by push_cast; rfl
    rw [h1, zpow_neg, zpow_natCast]
  have hpow_pos : 0 < (p : ℝ) ^ (k + 1) := pow_pos hp0 (k + 1)
  have hfrac : 1 / (1 + ((p : ℝ) ^ (k + 1))⁻¹) =
      (1 / (1 + (p : ℝ) ^ (k + 1))) * (p : ℝ) ^ (k + 1) := by
    have hpow_ne : (p : ℝ) ^ (k + 1) ≠ 0 := hpow_pos.ne'
    have h1_ne : 1 + (p : ℝ) ^ (k + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [hzpow, hfrac, mul_assoc, ← Real.rpow_natCast (p : ℝ) (k + 1),
    ← Real.rpow_add hp0]
  congr 2
  push_cast
  ring

private lemma hilbert_neg_tail_summable (p : ℕ) [Fact p.Prime] {r α : ℝ} (h1 : 1 / r + α < 1) :
    Summable (fun k : ℕ ↦ hardyHilbertSeriesTerm p hilbertKernel r α (-(k + 1 : ℤ))) := by
  have hp0 : (0 : ℝ) < p := prime_pos p
  refine Summable.of_nonneg_of_le
    (fun k ↦
      hardyHilbertSeriesTerm_nonneg p isHardyHilbertKernel_hilbertKernel r α (-(k + 1 : ℤ)))
    (fun k ↦ ?_)
    (summable_prime_rpow_of_neg p (sub_neg.mpr h1))
  rw [hilbert_neg_tail_eq p r α k]
  have hpow_pos : 0 < (p : ℝ) ^ (k + 1) := pow_pos hp0 (k + 1)
  have hden : 1 / (1 + (p : ℝ) ^ (k + 1)) ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
    calc 1 / (1 + (p : ℝ) ^ (k + 1))
      _ ≤ 1 / ((p : ℝ) ^ (k + 1)) := one_div_le_one_div_of_le hpow_pos (by linarith)
      _ = (p : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
          rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hp0.le]
  calc (1 / (1 + (p : ℝ) ^ (k + 1))) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / r + α))
    _ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / r + α)) :=
        mul_le_mul_of_nonneg_right hden (Real.rpow_nonneg hp0.le _)
    _ = (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / r + α - 1)) := by
        rw [← Real.rpow_add hp0]; congr 1; ring

/-- Summability of `hilbertKernel` whenever $0 < 1 / r + \alpha < 1$. -/
theorem summableHardyHilbertKernel_hilbertKernel (p : ℕ) [Fact p.Prime] {r α : ℝ}
    (h0 : 0 < 1 / r + α) (h1 : 1 / r + α < 1) :
    SummableHardyHilbertKernel p hilbertKernel r α := by
  rw [summableHardyHilbertKernel_iff, summable_int_iff_pos_and_neg]
  exact ⟨hilbert_pos_tail_summable p h0, hilbert_neg_tail_summable p h1⟩

/-- Series evaluation of the Hardy--Hilbert constant $C_{r,\alpha}$ for `hilbertKernel` when
$0 < 1 / r + \alpha < 1$. -/
theorem hardyHilbertConst_hilbertKernel_eq (p : ℕ) [Fact p.Prime] {r α : ℝ}
    (h0 : 0 < 1 / r + α) (h1 : 1 / r + α < 1) :
    hardyHilbertConst p hilbertKernel r α =
      2 * (1 - (p : ℝ)⁻¹) *
        (1 / 2 + ∑' k : ℕ, (1 / (1 + (p : ℝ) ^ (k + 1))) *
          ((p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / r + α)) +
            (p : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * (1 / r + α - 1)))) := by
  have hsum := summableHardyHilbertKernel_hilbertKernel p h0 h1
  have hpos := hilbert_pos_tail_summable p h0
  have hneg := hilbert_neg_tail_summable p h1
  rw [hardyHilbertConst_def, tsum_int_eq_zero_add_neg_add_pos hsum]
  congr 1
  have hzero : hardyHilbertSeriesTerm p hilbertKernel r α 0 = 1 / 2 := by
    rw [hardyHilbertSeriesTerm_def, hilbertKernel_def]; norm_num
  rw [hzero, add_assoc, ← hneg.tsum_add hpos]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [hilbert_neg_tail_eq p r α k, hardyHilbertSeriesTerm_def, hilbertKernel_def]
  have hz : (p : ℝ) ^ (k + 1 : ℤ) = (p : ℝ) ^ (k + 1) := by
    have h1' : (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [h1', zpow_natCast]
  have hc : -((k + 1 : ℤ) : ℝ) = -((k + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [hz, hc]
  ring

/-- Strict positivity of `hardyHilbertConst` for `hilbertKernel` when $0 < 1 / r + \alpha < 1$. -/
theorem hardyHilbertConst_hilbertKernel_pos (p : ℕ) [Fact p.Prime] {r α : ℝ}
    (h0 : 0 < 1 / r + α) (h1 : 1 / r + α < 1) :
    0 < hardyHilbertConst p hilbertKernel r α := by
  rw [hardyHilbertConst_hilbertKernel_eq p h0 h1]
  have hp0 : (0 : ℝ) < p := prime_pos p
  have htsum_nonneg : 0 ≤ ∑' k : ℕ, (1 / (1 + (p : ℝ) ^ (k + 1))) *
      ((p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / r + α)) +
        (p : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * (1 / r + α - 1))) :=
    tsum_nonneg fun k ↦ mul_nonneg (by positivity)
      (add_nonneg (Real.rpow_nonneg hp0.le _) (Real.rpow_nonneg hp0.le _))
  exact mul_pos (two_mul_one_sub_prime_inv_pos p) (by linarith)

/-- The Hardy kernel $K(u, v) = u^{-1} \mathbf{1}_{\{v \le u\}}$. -/
@[expose] noncomputable def hardyKernel (u v : ℝ) : ℝ :=
  by classical exact if v ≤ u then u⁻¹ else 0

theorem hardyKernel_def (u v : ℝ) :
    hardyKernel u v = by classical exact if v ≤ u then u⁻¹ else 0 := rfl

/-- The Hardy kernel is nonnegative and homogeneous of degree $-1$ on $(0, \infty)^2$. -/
theorem isHardyHilbertKernel_hardyKernel : IsHardyHilbertKernel hardyKernel := by
  classical
  rw [isHardyHilbertKernel_iff]
  refine ⟨fun u hu v _ ↦ ?_, fun ξ hξ u _ v _ ↦ ?_⟩
  · rw [hardyKernel_def]
    split_ifs <;> positivity
  · rw [hardyKernel_def, hardyKernel_def]
    have hiff : ξ * v ≤ ξ * u ↔ v ≤ u := mul_le_mul_iff_right₀ hξ
    by_cases hvu : v ≤ u
    · have hξvu : ξ * v ≤ ξ * u := hiff.mpr hvu
      rw [ite_eq_left hξvu, ite_eq_left hvu, mul_inv]
    · have hξvu : ¬ (ξ * v ≤ ξ * u) := fun h ↦ hvu (hiff.mp h)
      rw [ite_eq_right hξvu, ite_eq_right hvu, mul_zero]

private lemma hardy_pos_tail_zero (p : ℕ) [Fact p.Prime] (r α : ℝ) (k : ℕ) :
    hardyHilbertSeriesTerm p hardyKernel r α (k + 1 : ℤ) = 0 := by
  classical
  rw [hardyHilbertSeriesTerm_def, hardyKernel_def]
  have hgt : 1 < (p : ℝ) ^ (k + 1 : ℤ) :=
    one_lt_zpow₀ (one_lt_prime_real p) (by omega)
  rw [ite_eq_right hgt.not_ge, zero_mul]

private lemma hardy_neg_tail_eq (p : ℕ) [Fact p.Prime] (r α : ℝ) (k : ℕ) :
    hardyHilbertSeriesTerm p hardyKernel r α (-(k + 1 : ℤ)) =
      (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / r + α - 1)) := by
  classical
  rw [hardyHilbertSeriesTerm_def, hardyKernel_def]
  have hle : (p : ℝ) ^ (-(k + 1 : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (one_lt_prime_real p).le (by omega)
  rw [ite_eq_left hle, inv_one, one_mul]
  congr 1
  push_cast
  ring

/-- Summability of `hardyKernel` whenever $1 / r + \alpha < 1$. -/
theorem summableHardyHilbertKernel_hardyKernel (p : ℕ) [Fact p.Prime] {r α : ℝ}
    (h1 : 1 / r + α < 1) :
    SummableHardyHilbertKernel p hardyKernel r α := by
  rw [summableHardyHilbertKernel_iff, summable_int_iff_pos_and_neg]
  refine ⟨?_, ?_⟩
  · simp_rw [hardy_pos_tail_zero p r α]
    exact summable_zero
  · simp_rw [hardy_neg_tail_eq p r α]
    exact summable_prime_rpow_of_neg p (sub_neg.mpr h1)

/-- Series evaluation of the Hardy--Hilbert constant $C_{r,\alpha}$ for `hardyKernel` when
$1 / r + \alpha < 1$. -/
theorem hardyHilbertConst_hardyKernel_eq (p : ℕ) [Fact p.Prime] {r α : ℝ}
    (h1 : 1 / r + α < 1) :
    hardyHilbertConst p hardyKernel r α =
      2 * (1 - (p : ℝ)⁻¹) *
        (1 + ∑' k : ℕ, (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / r + α - 1))) := by
  classical
  have hsum := summableHardyHilbertKernel_hardyKernel p h1
  rw [hardyHilbertConst_def, tsum_int_eq_zero_add_neg_add_pos hsum]
  congr 1
  have hzero : hardyHilbertSeriesTerm p hardyKernel r α 0 = 1 := by
    rw [hardyHilbertSeriesTerm_def, hardyKernel_def, zpow_zero, ite_eq_left le_rfl]
    norm_num
  simp_rw [hzero, hardy_neg_tail_eq p r α, hardy_pos_tail_zero p r α, tsum_zero, add_zero]

/-- Closed-form geometric evaluation of `hardyHilbertConst` for `hardyKernel` when
$1 / r + \alpha < 1$. -/
theorem hardyHilbertConst_hardyKernel_eq_div (p : ℕ) [Fact p.Prime] {r α : ℝ}
    (h1 : 1 / r + α < 1) :
    hardyHilbertConst p hardyKernel r α =
      2 * (1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (1 / r + α - 1)) := by
  rw [hardyHilbertConst_hardyKernel_eq p h1]
  have hp0 : (0 : ℝ) < p := prime_pos p
  set q : ℝ := (p : ℝ) ^ (1 / r + α - 1)
  have hq0 : 0 ≤ q := Real.rpow_nonneg hp0.le _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (one_lt_prime_real p) (sub_neg.mpr h1)
  have hterm (k : ℕ) : (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / r + α - 1)) = q ^ (k + 1) := by
    dsimp only [q]
    rw [← Real.rpow_natCast _ (k + 1), ← Real.rpow_mul hp0.le, mul_comm]
  simp_rw [hterm]
  have hgeom : 1 + ∑' k : ℕ, q ^ (k + 1) = (1 - q)⁻¹ := by
    have h0 := (summable_geometric_of_lt_one hq0 hq1).tsum_eq_zero_add
    rw [pow_zero] at h0
    rw [← h0, tsum_geometric_of_lt_one hq0 hq1]
  rw [hgeom, div_eq_mul_inv]

/-- Strict positivity of `hardyHilbertConst` for `hardyKernel` when $1 / r + \alpha < 1$. -/
theorem hardyHilbertConst_hardyKernel_pos (p : ℕ) [Fact p.Prime] {r α : ℝ}
    (h1 : 1 / r + α < 1) :
    0 < hardyHilbertConst p hardyKernel r α := by
  rw [hardyHilbertConst_hardyKernel_eq_div p h1]
  have hden : 0 < 1 - (p : ℝ) ^ (1 / r + α - 1) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_prime_real p) (sub_neg.mpr h1))
  exact div_pos (two_mul_one_sub_prime_inv_pos p) hden

/-- The generalized Pólya kernel
$K_\lambda(u, v) = \frac{(u v)^{\lambda / 2}}{(\max(u, v))^{\lambda + 1}}$. -/
@[expose] noncomputable def polyaGenKernel (lam u v : ℝ) : ℝ :=
  (u * v) ^ (lam / 2) / (max u v) ^ (lam + 1)

theorem polyaGenKernel_def (lam u v : ℝ) :
    polyaGenKernel lam u v = (u * v) ^ (lam / 2) / (max u v) ^ (lam + 1) := rfl

/-- For every $\lambda \in \mathbb{R}$, `polyaGenKernel lam` is nonnegative and homogeneous of
degree $-1$ on $(0, \infty)^2$. -/
theorem isHardyHilbertKernel_polyaGenKernel (lam : ℝ) :
    IsHardyHilbertKernel (polyaGenKernel lam) := by
  rw [isHardyHilbertKernel_iff]
  refine ⟨fun u hu v hv ↦ ?_, fun ξ hξ u hu v hv ↦ ?_⟩
  · rw [polyaGenKernel_def]
    exact div_nonneg (Real.rpow_nonneg (mul_pos hu hv).le _)
      (Real.rpow_nonneg (lt_max_of_lt_left hu).le _)
  · rw [polyaGenKernel_def, polyaGenKernel_def]
    have hmul : (ξ * u) * (ξ * v) = (ξ ^ (2 : ℝ)) * (u * v) := by
      rw [Real.rpow_two]; ring
    have hnum : ((ξ * u) * (ξ * v)) ^ (lam / 2) = (ξ ^ lam) * (u * v) ^ (lam / 2) := by
      rw [hmul, Real.mul_rpow (Real.rpow_nonneg hξ.le _) (mul_pos hu hv).le,
        ← Real.rpow_mul hξ.le, show (2 : ℝ) * (lam / 2) = lam by ring]
    have hmax : max (ξ * u) (ξ * v) = ξ * max u v := (mul_max_of_nonneg u v hξ.le).symm
    have hden : (max (ξ * u) (ξ * v)) ^ (lam + 1) =
        (ξ ^ lam * ξ) * (max u v) ^ (lam + 1) := by
      rw [hmax, Real.mul_rpow hξ.le (lt_max_of_lt_left hu).le,
        Real.rpow_add hξ lam 1, Real.rpow_one]
    have hξlam_ne : ξ ^ lam ≠ 0 := (Real.rpow_pos_of_pos hξ lam).ne'
    have hξ_ne : ξ ≠ 0 := hξ.ne'
    have hm_ne : (max u v) ^ (lam + 1) ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_max_of_lt_left hu) (lam + 1)).ne'
    rw [hnum, hden]
    field_simp

private lemma polya_pos_tail_eq (p : ℕ) [Fact p.Prime] (lam r α : ℝ) (k : ℕ) :
    hardyHilbertSeriesTerm p (polyaGenKernel lam) r α (k + 1 : ℤ) =
      (p : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * (1 / r + α + lam / 2)) := by
  have hp0 : (0 : ℝ) < p := prime_pos p
  rw [hardyHilbertSeriesTerm_def, polyaGenKernel_def]
  set m : ℝ := ((k + 1 : ℕ) : ℝ)
  have hz : (p : ℝ) ^ (k + 1 : ℤ) = (p : ℝ) ^ m := by
    rw [← Real.rpow_intCast]; dsimp only [m]; push_cast; rfl
  have hm_ge1 : 1 ≤ (p : ℝ) ^ m :=
    Real.one_le_rpow (one_lt_prime_real p).le (by dsimp only [m]; positivity)
  have hc : -((k + 1 : ℤ) : ℝ) = -m := by dsimp only [m]; push_cast; rfl
  rw [hz, hc, one_mul, max_eq_right hm_ge1, ← Real.rpow_mul hp0.le, ← Real.rpow_mul hp0.le,
    ← Real.rpow_sub hp0, ← Real.rpow_add hp0]
  congr 1
  ring

private lemma polya_neg_tail_eq (p : ℕ) [Fact p.Prime] (lam r α : ℝ) (k : ℕ) :
    hardyHilbertSeriesTerm p (polyaGenKernel lam) r α (-(k + 1 : ℤ)) =
      (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / r + α - 1 - lam / 2)) := by
  have hp0 : (0 : ℝ) < p := prime_pos p
  rw [hardyHilbertSeriesTerm_def, polyaGenKernel_def]
  set m : ℝ := ((k + 1 : ℕ) : ℝ)
  have hz : (p : ℝ) ^ (-(k + 1 : ℤ)) = (p : ℝ) ^ (-m) := by
    rw [← Real.rpow_intCast]; dsimp only [m]; push_cast; ring_nf
  have hm_le1 : (p : ℝ) ^ (-m) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_lt_prime_real p).le
      (by dsimp only [m]; have : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _; linarith)
  rw [hz, one_mul, max_eq_left hm_le1, Real.one_rpow, div_one,
    ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
  congr 1
  dsimp only [m]
  push_cast
  ring

/-- Summability of `polyaGenKernel lam` whenever $-\lambda / 2 < 1 / r + \alpha < \lambda / 2 + 1$.
-/
theorem summableHardyHilbertKernel_polyaGenKernel (p : ℕ) [Fact p.Prime] {lam r α : ℝ}
    (h_lo : -lam / 2 < 1 / r + α) (h_hi : 1 / r + α < lam / 2 + 1) :
    SummableHardyHilbertKernel p (polyaGenKernel lam) r α := by
  rw [summableHardyHilbertKernel_iff, summable_int_iff_pos_and_neg]
  refine ⟨?_, ?_⟩
  · simp_rw [polya_pos_tail_eq p lam r α]
    have hexp : ∀ k : ℕ, -((k + 1 : ℕ) : ℝ) * (1 / r + α + lam / 2) =
        ((k + 1 : ℕ) : ℝ) * -(1 / r + α + lam / 2) := fun _ ↦ by ring
    simp_rw [hexp]
    exact summable_prime_rpow_of_neg p (by linarith)
  · simp_rw [polya_neg_tail_eq p lam r α]
    exact summable_prime_rpow_of_neg p (by linarith)

/-- Series evaluation of `hardyHilbertConst` for `polyaGenKernel lam` when
$-\lambda / 2 < 1 / r + \alpha < \lambda / 2 + 1$. -/
theorem hardyHilbertConst_polyaGenKernel_eq (p : ℕ) [Fact p.Prime] {lam r α : ℝ}
    (h_lo : -lam / 2 < 1 / r + α) (h_hi : 1 / r + α < lam / 2 + 1) :
    hardyHilbertConst p (polyaGenKernel lam) r α =
      2 * (1 - (p : ℝ)⁻¹) *
        (1 + ∑' k : ℕ,
          ((p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / r + α - 1 - lam / 2)) +
            (p : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * (1 / r + α + lam / 2)))) := by
  have hsum := summableHardyHilbertKernel_polyaGenKernel p h_lo h_hi
  have hpos : Summable (fun k : ℕ ↦ (p : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * (1 / r + α + lam / 2))) := by
    have hexp : ∀ k : ℕ, -((k + 1 : ℕ) : ℝ) * (1 / r + α + lam / 2) =
        ((k + 1 : ℕ) : ℝ) * -(1 / r + α + lam / 2) := fun _ ↦ by ring
    simp_rw [hexp]
    exact summable_prime_rpow_of_neg p (by linarith)
  have hneg : Summable (fun k : ℕ ↦
      (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / r + α - 1 - lam / 2))) :=
    summable_prime_rpow_of_neg p (by linarith)
  rw [hardyHilbertConst_def, tsum_int_eq_zero_add_neg_add_pos hsum]
  congr 1
  have hzero : hardyHilbertSeriesTerm p (polyaGenKernel lam) r α 0 = 1 := by
    rw [hardyHilbertSeriesTerm_def, polyaGenKernel_def]
    simp [Real.one_rpow]
  simp_rw [hzero, polya_neg_tail_eq p lam r α, polya_pos_tail_eq p lam r α]
  rw [add_assoc, hneg.tsum_add hpos]

/-- Strict positivity of `hardyHilbertConst` for `polyaGenKernel lam` when
$-\lambda / 2 < 1 / r + \alpha < \lambda / 2 + 1$. -/
theorem hardyHilbertConst_polyaGenKernel_pos (p : ℕ) [Fact p.Prime] {lam r α : ℝ}
    (h_lo : -lam / 2 < 1 / r + α) (h_hi : 1 / r + α < lam / 2 + 1) :
    0 < hardyHilbertConst p (polyaGenKernel lam) r α := by
  rw [hardyHilbertConst_polyaGenKernel_eq p h_lo h_hi]
  have hp0 : (0 : ℝ) < p := prime_pos p
  have htsum_nonneg : 0 ≤ ∑' k : ℕ,
      ((p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / r + α - 1 - lam / 2)) +
        (p : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * (1 / r + α + lam / 2))) :=
    tsum_nonneg fun _ ↦ add_nonneg (Real.rpow_nonneg hp0.le _) (Real.rpow_nonneg hp0.le _)
  exact mul_pos (two_mul_one_sub_prime_inv_pos p) (by linarith)

/-- The Hardy--Littlewood--Pólya kernel $K(u, v) = \frac{1}{\max(u, v)}$. -/
@[expose] noncomputable def hlpKernel (u v : ℝ) : ℝ := 1 / max u v

theorem hlpKernel_def (u v : ℝ) : hlpKernel u v = 1 / max u v := rfl

/-- Identification of `hlpKernel` with `polyaGenKernel 0`. -/
theorem hlpKernel_eq_polyaGenKernel_zero (u v : ℝ) :
    hlpKernel u v = polyaGenKernel 0 u v := by
  rw [hlpKernel_def, polyaGenKernel_def, zero_div, Real.rpow_zero, zero_add, Real.rpow_one]

/-- The Hardy--Littlewood--Pólya kernel is nonnegative and homogeneous of degree $-1$ on
$(0, \infty)^2$. -/
theorem isHardyHilbertKernel_hlpKernel : IsHardyHilbertKernel hlpKernel := by
  have heq : hlpKernel = polyaGenKernel 0 :=
    funext fun u ↦ funext fun v ↦ hlpKernel_eq_polyaGenKernel_zero u v
  rw [heq]
  exact isHardyHilbertKernel_polyaGenKernel 0

/-- Equality of `hardyHilbertConst` for `hlpKernel` and `polyaGenKernel 0`. -/
theorem hardyHilbertConst_hlpKernel_eq_polyaGenKernel_zero (p : ℕ) (r α : ℝ) :
    hardyHilbertConst p hlpKernel r α = hardyHilbertConst p (polyaGenKernel 0) r α := by
  have heq : hlpKernel = polyaGenKernel 0 :=
    funext fun u ↦ funext fun v ↦ hlpKernel_eq_polyaGenKernel_zero u v
  rw [heq]

/-- Summability of `hlpKernel` whenever $0 < 1 / r + \alpha < 1$. -/
theorem summableHardyHilbertKernel_hlpKernel (p : ℕ) [Fact p.Prime] {r α : ℝ}
    (h0 : 0 < 1 / r + α) (h1 : 1 / r + α < 1) :
    SummableHardyHilbertKernel p hlpKernel r α := by
  have heq : hlpKernel = polyaGenKernel 0 :=
    funext fun u ↦ funext fun v ↦ hlpKernel_eq_polyaGenKernel_zero u v
  rw [heq]
  exact summableHardyHilbertKernel_polyaGenKernel p (by linarith) (by linarith)

/-- Series evaluation of `hardyHilbertConst` for `hlpKernel` when $0 < 1 / r + \alpha < 1$. -/
theorem hardyHilbertConst_hlpKernel_eq (p : ℕ) [Fact p.Prime] {r α : ℝ}
    (h0 : 0 < 1 / r + α) (h1 : 1 / r + α < 1) :
    hardyHilbertConst p hlpKernel r α =
      2 * (1 - (p : ℝ)⁻¹) *
        (1 + ∑' k : ℕ,
          ((p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / r + α - 1)) +
            (p : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * (1 / r + α)))) := by
  rw [hardyHilbertConst_hlpKernel_eq_polyaGenKernel_zero,
    hardyHilbertConst_polyaGenKernel_eq p (by linarith) (by linarith)]
  simp only [zero_div, sub_zero, add_zero]

/-- Strict positivity of `hardyHilbertConst` for `hlpKernel` when $0 < 1 / r + \alpha < 1$. -/
theorem hardyHilbertConst_hlpKernel_pos (p : ℕ) [Fact p.Prime] {r α : ℝ}
    (h0 : 0 < 1 / r + α) (h1 : 1 / r + α < 1) :
    0 < hardyHilbertConst p hlpKernel r α := by
  rw [hardyHilbertConst_hlpKernel_eq_polyaGenKernel_zero]
  exact hardyHilbertConst_polyaGenKernel_pos p (by linarith) (by linarith)

end Papers.arxiv_2303_11652
