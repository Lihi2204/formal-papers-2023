module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Eskenazis, Haonan Zhang,
   "Approximation of polynomials from Walsh tail spaces", arXiv:2311.09021,
   https://arxiv.org/abs/2311.09021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.Hitczenko
public import Papers.arxiv_2311_09021.Defs

/-!
# Tail-Space Moment Comparison, Dual Hitczenko Formula, and Holmstedt `(2, ⊤)` Equivalence

Duality results from Eskenazis–Zhang (`arXiv:2311.09021`, *Approximation of polynomials from Walsh
tail spaces*):

1. **Dual moment comparison (`prop:dual-mom`, `eq:dual-mom`)**: exact equivalence between moment
   comparison for degree-$\le k$ Walsh polynomials and $L^{p^*}$–$L^{q^*}$ tail-distance comparison
   with the same optimal constant `momentCompConst p q k`, reverse bound, degree-$0$ identity, and
   the Rademacher sum $L^r$ equivalence for $1 < r \le \infty$.
2. **Dual Hitczenko formula (`thm:dual-hit`)**: dimension-free, exponent-uniform two-sided
   equivalence between `tailInfDist n 1 r f` ($1 < r \le \infty$) and `dualHitczenkoExpr r f`.
3. **Holmstedt `(2, ⊤)` formula (`eq:ele`)**: equivalence between the explicit head-$\ell^2$ plus
   tail-weighted minimum and `TauCeti.seqKFunctional 2 ⊤ k a` for antitone nonnegative `a`, plus
   permutation invariance.
4. **Active joint non-vacuity witnesses** on `Fin 3 → Bool` for `prop:dual-mom` and `thm:dual-hit`.

## Main declarations

- `BooleanFunction.WalshTail.tailInfDist_le_momentCompConst_mul`,
  `BooleanFunction.WalshTail.momentCompConst_le_of_forall_tailInfDist`,
  `BooleanFunction.WalshTail.momentCompConst_eq_sInf_tailInfDist`,
  `BooleanFunction.WalshTail.forall_cubeELpNorm_le_iff_forall_tailInfDist_le`,
  `BooleanFunction.WalshTail.tailInfDist_dual_reverse`,
  `BooleanFunction.WalshTail.tailInfDist_zero_eq_abs_cubeExpect`,
  `BooleanFunction.WalshTail.tailInfDist_rademacherSum_two`,
  `BooleanFunction.WalshTail.tailInfDist_rademacherSum_equiv`.
- `BooleanFunction.WalshTail.dualHitczenkoExpr`,
  `BooleanFunction.WalshTail.dualHitczenkoExpr_def`,
  `BooleanFunction.WalshTail.dualHitczenkoExpr_nonneg`,
  `BooleanFunction.WalshTail.norm_toLp_top_fourierCoeff_eq_sup'`,
  `BooleanFunction.WalshTail.dualHitczenkoExpr_eq_sup'`,
  `BooleanFunction.WalshTail.one_sub_inv_toReal_eq`,
  `BooleanFunction.WalshTail.dual_hitczenko_bounds`.
- `BooleanFunction.WalshTail.holmstedtTwoTop_eq_min`,
  `BooleanFunction.WalshTail.holmstedtTwoTop_equiv_seqKFunctional`,
  `BooleanFunction.WalshTail.seqKFunctional_two_top_comp_equiv`.
- `BooleanFunction.WalshTail.prop_dual_mom_fin_three_witness`,
  `BooleanFunction.WalshTail.dual_hitczenko_fin_three_witness`.

## Source correspondence

- `main.tex`:
  - , lines 144–152, 242–252:
    `tailInfDist_le_momentCompConst_mul`, `momentCompConst_le_of_forall_tailInfDist`,
    `momentCompConst_eq_sInf_tailInfDist`, `forall_cubeELpNorm_le_iff_forall_tailInfDist_le`,
    `tailInfDist_dual_reverse`, `tailInfDist_zero_eq_abs_cubeExpect`,
    `tailInfDist_rademacherSum_two`, `tailInfDist_rademacherSum_equiv`.
  - , lines 154–159, 256–282:
    `dualHitczenkoExpr`, `dual_hitczenko_bounds`.
  - , lines 181–185:
    `holmstedtTwoTop_eq_min`, `holmstedtTwoTop_equiv_seqKFunctional`,
    `seqKFunctional_two_top_comp_equiv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace BooleanFunction.WalshTail

open MeasureTheory
open CommunicationComplexity (boolSign boolSign_false boolSign_true)
open scoped BigOperators BooleanFunction ENNReal

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Common Hypercube and Sign-Unit Helpers -/

section Helpers

private lemma cubeInner_sub_walshTail {n k : ℕ} {f g h : Ω[Fin n] → ℝ}
    (hg : g ∈ walshTailSubspace n k) (hh : h ∈ walshLowSubspace n k) :
    cubeInner f h = cubeInner (f - g) h := by
  change cubeInner f h = cubeInner (fun x ↦ f x - g x) h
  rw [cubeInner_sub_left,
    cubeInner_eq_zero_of_mem_walshTailSubspace_of_mem_walshLowSubspace hg hh, sub_zero]

private lemma hasFourierDegreeLE_rademacherLin {n : ℕ} (a : Fin n → ℝ) :
    HasFourierDegreeLE 1 (fun x : Ω[Fin n] ↦ ∑ i : Fin n, a i * σ (x i)) := by
  have hsum : (fun x : Ω[Fin n] ↦ ∑ i : Fin n, a i * σ (x i)) =
      fun x ↦ ∑ i : Fin n, (fun y ↦ a i * walshChar {i} y) x := by
    ext x; simp [walshChar_singleton]
  rw [hsum]
  intro S hS
  rw [fourierCoeff_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hdeg : HasFourierDegreeLE 1 (fun y : Ω[Fin n] ↦ a i * walshChar {i} y) :=
    (hasFourierDegreeLE_walshChar (by simp)).smul (a i)
  exact hdeg S hS

private lemma fourierCoeff_rademacherLin_singleton {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    fourierCoeff (fun x : Ω[Fin n] ↦ ∑ j : Fin n, a j * σ (x j)) {i} = a i := by
  have hsum : (fun x : Ω[Fin n] ↦ ∑ j : Fin n, a j * σ (x j)) =
      fun x ↦ ∑ j : Fin n, (fun y ↦ a j * walshChar {j} y) x := by
    ext x; simp [walshChar_singleton]
  rw [hsum, fourierCoeff_sum]
  simp_rw [fourierCoeff_smul, fourierCoeff_walshChar]
  rw [Finset.sum_eq_single i
    (fun j _ hji ↦ by
      simp [show ({j} : Finset (Fin n)) ≠ {i} from fun h ↦ hji (Finset.singleton_injective h)])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

private lemma fourierCoeff_rademacherLin_of_card_ne_one {n : ℕ} (a : Fin n → ℝ)
    {S : Finset (Fin n)} (hS : S.card ≠ 1) :
    fourierCoeff (fun x : Ω[Fin n] ↦ ∑ j : Fin n, a j * σ (x j)) S = 0 := by
  have hsum : (fun x : Ω[Fin n] ↦ ∑ j : Fin n, a j * σ (x j)) =
      fun x ↦ ∑ j : Fin n, (fun y ↦ a j * walshChar {j} y) x := by
    ext x; simp [walshChar_singleton]
  rw [hsum, fourierCoeff_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [fourierCoeff_smul, fourierCoeff_walshChar]
  have hne : ({j} : Finset (Fin n)) ≠ S := fun h ↦ hS (h ▸ Finset.card_singleton j)
  simp [hne]

private lemma cubeInner_rademacherLin {n : ℕ} (a : Fin n → ℝ) (h : Ω[Fin n] → ℝ) :
    cubeInner (fun x : Ω[Fin n] ↦ ∑ i : Fin n, a i * σ (x i)) h =
      ∑ i : Fin n, a i * fourierCoeff h {i} := by
  classical
  rw [plancherel]
  have hsub : (Finset.univ.map ⟨fun i : Fin n ↦ ({i} : Finset (Fin n)),
      Finset.singleton_injective⟩) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [fourierCoeff_rademacherLin_singleton]
  · intro S _ hnot
    have hcard : S.card ≠ 1 := by
      intro h1
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      exact hnot (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    rw [fourierCoeff_rademacherLin_of_card_ne_one a hcard, zero_mul]

private def boolToUnits : Bool ≃ ℤˣ where
  toFun b := if b then -1 else 1
  invFun u := if u = 1 then false else true
  left_inv b := by cases b <;> decide
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma boolToUnits_coe_real (b : Bool) : ((boolToUnits b : ℤ) : ℝ) = σ b := by
  cases b <;> simp [boolToUnits, boolSign_false, boolSign_true]

private lemma cubeExpect_abs_add_rademacher_rpow_eq_rademacherMoment {n : ℕ} {p : ℝ}
    (a₀ : ℝ) (a : Fin n → ℝ) :
    (cubeExpect (fun x : Ω[Fin n] ↦ |a₀ + ∑ i : Fin n, a i * σ (x i)| ^ p)) ^ (1 / p) =
      TauCeti.rademacherMomentKhintchine p (Fin.cons a₀ a) := by
  rw [← TauCeti.expect_abs_add_mul_rademacher_rpow_eq_rademacherMoment p a₀ a]
  congr 1
  have hu : (@Finset.univ Ω[Fin n] instFintypeBoolCube) =
      (@Finset.univ Ω[Fin n] Pi.instFintype) := by
    ext x; simp [@Finset.mem_univ _ Pi.instFintype]
  let e : Ω[Fin n] ≃ (Fin n → ℤˣ) :=
    { toFun := fun x i ↦ boolToUnits (x i)
      invFun := fun ε i ↦ boolToUnits.symm (ε i)
      left_inv := fun x ↦ funext fun i ↦ boolToUnits.left_inv (x i)
      right_inv := fun ε ↦ funext fun i ↦ boolToUnits.right_inv (ε i) }
  rw [cubeExpect_def, Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card ℤˣ = 2 by decide, Nat.cast_pow, Nat.cast_ofNat, hu]
  congr 1
  refine Fintype.sum_equiv e
    (fun x ↦ |a₀ + ∑ i : Fin n, a i * σ (x i)| ^ p)
    (fun ε ↦ |a₀ + ∑ i : Fin n, (ε i : ℝ) * a i| ^ p) fun x ↦ ?_
  dsimp [e]
  simp_rw [boolToUnits_coe_real, mul_comm]

private lemma cubeELpNorm_affine_rademacher_eq_rademacherMoment {n : ℕ} {r : ℝ≥0∞}
    (hr1 : 1 ≤ r) (hr_top : r ≠ ⊤) (a₀ : ℝ) (a : Fin n → ℝ) :
    cubeELpNorm r (fun x : Ω[Fin n] ↦ a₀ + ∑ i : Fin n, a i * σ (x i)) =
      TauCeti.rademacherMomentKhintchine r.toReal (Fin.cons a₀ a) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  rw [cubeELpNorm_eq_cubeLpNorm hr0 hr_top, cubeLpNorm_def]
  exact cubeExpect_abs_add_rademacher_rpow_eq_rademacherMoment a₀ a

end Helpers

/-! ### 1. Dual Moment Comparison (`prop:dual-mom`, `eq:dual-mom`) -/

section DualMomentComparison

private lemma forall_tailInfDist_le_of_forall_cubeELpNorm_le {p q p' q' : ℝ≥0∞}
    [p.HolderConjugate p'] [q.HolderConjugate q'] {k n : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ f : Ω[Fin n] → ℝ, HasFourierDegreeLE k f →
      cubeELpNorm q f ≤ C * cubeELpNorm p f)
    (f : Ω[Fin n] → ℝ) :
    tailInfDist n k p' f ≤ C * tailInfDist n k q' f := by
  have _ : Fact (1 ≤ q') := ⟨ENNReal.HolderConjugate.one_le q' q⟩
  obtain ⟨h, hh, hh_norm, hh_eq⟩ :=
    exists_walshLowSubspace_cubeInner_eq_tailInfDist n k (r := p) (s := p') f
  obtain ⟨g, hg, hg_eq⟩ := exists_tailInfDist_eq n k q' f
  have hdeg : HasFourierDegreeLE k h := (mem_walshLowSubspace_iff).mp hh
  calc tailInfDist n k p' f
      = cubeInner f h := hh_eq.symm
    _ = cubeInner (f - g) h := cubeInner_sub_walshTail hg hh
    _ ≤ |cubeInner (f - g) h| := le_abs_self _
    _ ≤ cubeELpNorm q' (f - g) * cubeELpNorm q h :=
        abs_cubeInner_le_cubeELpNorm_mul (r := q') (s := q) (f - g) h
    _ ≤ tailInfDist n k q' f * (C * cubeELpNorm p h) := by
        rw [hg_eq]
        exact mul_le_mul_of_nonneg_left (hC h hdeg) (tailInfDist_nonneg n k q' f)
    _ ≤ tailInfDist n k q' f * (C * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh_norm hC0)
          (tailInfDist_nonneg n k q' f)
    _ = C * tailInfDist n k q' f := by ring

private lemma forall_cubeELpNorm_le_of_forall_tailInfDist_le {p q p' q' : ℝ≥0∞}
    [p.HolderConjugate p'] [q.HolderConjugate q'] {k n : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : Ω[Fin n] → ℝ, tailInfDist n k p' u ≤ C * tailInfDist n k q' u)
    (f : Ω[Fin n] → ℝ) (hf : HasFourierDegreeLE k f) :
    cubeELpNorm q f ≤ C * cubeELpNorm p f := by
  have _ : Fact (1 ≤ p') := ⟨ENNReal.HolderConjugate.one_le p' p⟩
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_cubeELpNorm_dual_eq (r := q) (s := q') f
  obtain ⟨g, hg, hg_eq⟩ := exists_tailInfDist_eq n k p' u
  have hf_mem : f ∈ walshLowSubspace n k := (mem_walshLowSubspace_iff).mpr hf
  have hbound : cubeELpNorm q f ≤ tailInfDist n k p' u * cubeELpNorm p f := by
    calc cubeELpNorm q f
        = cubeInner f u := hu_eq.symm
      _ = cubeInner u f := cubeInner_comm f u
      _ = cubeInner (u - g) f := cubeInner_sub_walshTail hg hf_mem
      _ ≤ |cubeInner (u - g) f| := le_abs_self _
      _ ≤ cubeELpNorm p' (u - g) * cubeELpNorm p f :=
          abs_cubeInner_le_cubeELpNorm_mul (r := p') (s := p) (u - g) f
      _ = tailInfDist n k p' u * cubeELpNorm p f := by rw [hg_eq]
  have htail : tailInfDist n k p' u ≤ C := by
    calc tailInfDist n k p' u
        ≤ C * tailInfDist n k q' u := hC u
      _ ≤ C * cubeELpNorm q' u :=
          mul_le_mul_of_nonneg_left (tailInfDist_le_cubeELpNorm n k q' u) hC0
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hu_norm hC0
      _ = C := mul_one C
  exact hbound.trans (mul_le_mul_of_nonneg_right htail (cubeELpNorm_nonneg p f))

/-- **Dual moment comparison (`prop:dual-mom`, `eq:dual-mom`)**: for `1 ≤ p ≤ q < ∞`,
conjugate exponents `p', q'`, `k ≤ n`, and any `f : (Fin n → Bool) → ℝ`,
`tailInfDist n k p' f ≤ momentCompConst p q k * tailInfDist n k q' f`. -/
theorem tailInfDist_le_momentCompConst_mul {p q p' q' : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hq : q ≠ ⊤) [p.HolderConjugate p']
    [q.HolderConjugate q'] {k n : ℕ} (hn : k ≤ n) (f : Ω[Fin n] → ℝ) :
    tailInfDist n k p' f ≤ momentCompConst p q k * tailInfDist n k q' f :=
  forall_tailInfDist_le_of_forall_cubeELpNorm_le (momentCompConst_nonneg p q k)
    (fun _ hf ↦ HasFourierDegreeLE.cubeELpNorm_le_momentCompConst hp hpq hq hn hf) f

/-- Least-constant property for `eq:dual-mom`: for any conjugate exponent pairs `(p, p')` and
`(q, q')` in `[1, ∞]`, any `C ≥ 0` valid in `eq:dual-mom` for all `n ≥ k` satisfies
`momentCompConst p q k ≤ C`. -/
theorem momentCompConst_le_of_forall_tailInfDist {p q p' q' : ℝ≥0∞}
    [p.HolderConjugate p'] [q.HolderConjugate q'] {k : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ {n : ℕ}, k ≤ n → ∀ f : Ω[Fin n] → ℝ,
      tailInfDist n k p' f ≤ C * tailInfDist n k q' f) :
    momentCompConst p q k ≤ C :=
  momentCompConst_le_of_forall hC0 fun hn _ hf ↦
    forall_cubeELpNorm_le_of_forall_tailInfDist_le hC0 (hC hn) _ hf

/-- Exact `sInf` characterization of `momentCompConst p q k` as the least constant in
`eq:dual-mom` (`prop:dual-mom`). -/
theorem momentCompConst_eq_sInf_tailInfDist {p q p' q' : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hq : q ≠ ⊤) [p.HolderConjugate p'] [q.HolderConjugate q'] (k : ℕ) :
    momentCompConst p q k =
      sInf {C : ℝ | 0 ≤ C ∧ ∀ {n : ℕ}, k ≤ n → ∀ f : Ω[Fin n] → ℝ,
        tailInfDist n k p' f ≤ C * tailInfDist n k q' f} := by
  let S : Set ℝ := {C : ℝ | 0 ≤ C ∧ ∀ {n : ℕ}, k ≤ n → ∀ f : Ω[Fin n] → ℝ,
    tailInfDist n k p' f ≤ C * tailInfDist n k q' f}
  have hmem : momentCompConst p q k ∈ S :=
    ⟨momentCompConst_nonneg p q k, fun hn f ↦
      tailInfDist_le_momentCompConst_mul hp hpq hq hn f⟩
  refine le_antisymm ?_ (csInf_le ⟨0, fun _ h ↦ h.1⟩ hmem)
  exact le_csInf ⟨_, hmem⟩ fun C ⟨hC0, hC⟩ ↦
    momentCompConst_le_of_forall_tailInfDist hC0 hC

/-- Full `prop:dual-mom` equivalence: for any conjugate exponent pairs `(p, p')` and `(q, q')` in
`[1, ∞]` and any `C ≥ 0`, the moment comparison inequality on degree-`≤ k` polynomials holds for
all `n ≥ k` iff the dual tail-distance inequality holds for all `n ≥ k`. -/
theorem forall_cubeELpNorm_le_iff_forall_tailInfDist_le {p q p' q' : ℝ≥0∞}
    [p.HolderConjugate p'] [q.HolderConjugate q'] (k : ℕ) {C : ℝ} (hC0 : 0 ≤ C) :
    (∀ {n : ℕ}, k ≤ n → ∀ f : Ω[Fin n] → ℝ,
        HasFourierDegreeLE k f → cubeELpNorm q f ≤ C * cubeELpNorm p f) ↔
      (∀ {n : ℕ}, k ≤ n → ∀ f : Ω[Fin n] → ℝ,
        tailInfDist n k p' f ≤ C * tailInfDist n k q' f) :=
  ⟨fun h _ hn f ↦ forall_tailInfDist_le_of_forall_cubeELpNorm_le hC0 (h hn) f,
    fun h _ hn f hf ↦ forall_cubeELpNorm_le_of_forall_tailInfDist_le hC0 (h hn) f hf⟩

/-- Reverse of `eq:dual-mom` with constant `1`: for `p ≤ q` and conjugate exponents `p', q'`,
we have `q' ≤ p'` and hence `tailInfDist n k q' f ≤ tailInfDist n k p' f`. -/
theorem tailInfDist_dual_reverse {p q p' q' : ℝ≥0∞} (hpq : p ≤ q)
    [p.HolderConjugate p'] [q.HolderConjugate q'] (n k : ℕ) (f : Ω[Fin n] → ℝ) :
    tailInfDist n k q' f ≤ tailInfDist n k p' f := by
  have hinv : p'⁻¹ ≤ q'⁻¹ := by
    rw [← ENNReal.HolderConjugate.one_sub_inv p p', ← ENNReal.HolderConjugate.one_sub_inv q q']
    exact tsub_le_tsub_left (ENNReal.inv_le_inv.mpr hpq) 1
  exact tailInfDist_mono (ENNReal.inv_le_inv.mp hinv) f

/-- Degree-`0` remark (`main.tex:152`): for all `1 ≤ r`, `tailInfDist n 0 r f = |cubeExpect f|`. -/
theorem tailInfDist_zero_eq_abs_cubeExpect (n : ℕ) (r : ℝ≥0∞) [hr : Fact (1 ≤ r)]
    (f : Ω[Fin n] → ℝ) :
    tailInfDist n 0 r f = |cubeExpect f| := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr.out).ne'
  refine le_antisymm ?_ (le_tailInfDist_iff.mpr fun g hg ↦ ?_)
  · let g₀ : Ω[Fin n] → ℝ := f - fun _ ↦ cubeExpect f
    have hg₀ : g₀ ∈ walshTailSubspace n 0 := fun S hS ↦ by
      obtain rfl : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
      change fourierCoeff (fun x ↦ f x - cubeExpect f) ∅ = 0
      rw [fourierCoeff_sub, fourierCoeff_empty, fourierCoeff_empty, cubeExpect_const, sub_self]
    refine (tailInfDist_le hg₀).trans_eq ?_
    rw [show f - g₀ = fun _ ↦ cubeExpect f by ext x; simp [g₀], cubeELpNorm_const hr0]
  · have hg0 : cubeExpect g = 0 := by
      simpa only [fourierCoeff_empty] using hg ∅ (Nat.zero_le 0)
    calc |cubeExpect f|
        = |cubeExpect (fun x ↦ f x - g x)| := by rw [cubeExpect_sub, hg0, sub_zero]
      _ ≤ cubeExpect (fun x ↦ |f x - g x|) := abs_cubeExpect_le _
      _ = cubeELpNorm 1 (f - g) := (cubeELpNorm_one_eq _).symm
      _ ≤ cubeELpNorm r (f - g) := cubeELpNorm_mono hr.out _

/-- Exact $L^2$ tail distance of the Rademacher sum `rademacherSum n` for all `1 ≤ k`:
`tailInfDist n k 2 (rademacherSum n) = Real.sqrt n`. -/
theorem tailInfDist_rademacherSum_two {n k : ℕ} (hk : 1 ≤ k) :
    tailInfDist n k 2 (rademacherSum n) = Real.sqrt n := by
  refine le_antisymm ?_ (le_tailInfDist_iff.mpr fun g hg ↦ ?_)
  · refine (tailInfDist_le_cubeELpNorm n k 2 (rademacherSum n)).trans_eq ?_
    rw [cubeELpNorm_two_eq, cubeLpNorm_two_rademacherSum]
  · have hmem : rademacherSum n ∈ walshLowSubspace n k :=
      walshLowSubspace_mono hk (hasFourierDegreeLE_rademacherSum n)
    have horth : cubeInner (rademacherSum n) g = 0 := by
      rw [cubeInner_comm]
      exact cubeInner_eq_zero_of_mem_walshTailSubspace_of_mem_walshLowSubspace hg hmem
    have hsq : Real.sqrt n ^ 2 ≤ cubeELpNorm 2 (rademacherSum n - g) ^ 2 := by
      rw [cubeELpNorm_two_sq, Real.sq_sqrt (Nat.cast_nonneg n)]
      have h2 : cubeExpect (fun x ↦ rademacherSum n x ^ 2) = n := by
        rw [← cubeLpNorm_two_sq, cubeLpNorm_two_rademacherSum, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hexp : cubeExpect (fun x ↦ (rademacherSum n - g) x ^ 2) =
          cubeExpect (fun x ↦ rademacherSum n x ^ 2) - 2 * cubeInner (rademacherSum n) g +
            cubeExpect (fun x ↦ g x ^ 2) := by
        change cubeExpect (fun x ↦ (rademacherSum n x - g x) ^ 2) = _
        have hfun : (fun x : Ω[Fin n] ↦ (rademacherSum n x - g x) ^ 2) =
            fun x ↦ rademacherSum n x ^ 2 - 2 * (rademacherSum n x * g x) + g x ^ 2 := by
          ext x; ring
        rw [hfun, cubeExpect_add, cubeExpect_sub, cubeExpect_smul, cubeInner_def]
      rw [hexp, h2, horth, mul_zero, sub_zero]
      exact le_add_of_nonneg_right (cubeExpect_nonneg fun x ↦ sq_nonneg (g x))
    calc Real.sqrt n
        = Real.sqrt (Real.sqrt n ^ 2) := (Real.sqrt_sq (Real.sqrt_nonneg n)).symm
      _ ≤ Real.sqrt (cubeELpNorm 2 (rademacherSum n - g) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = cubeELpNorm 2 (rademacherSum n - g) := Real.sqrt_sq (cubeELpNorm_nonneg 2 _)

/-- Remark (`main.tex:163–166`) deduced from `eq:dual-mom`: for `1 < r ≤ ∞` and `1 ≤ k ≤ n`,
`tailInfDist n k r (rademacherSum n)` is comparable to `Real.sqrt n` with explicit positive
constants depending only on `r` and `k`. -/
theorem tailInfDist_rademacherSum_equiv {r : ℝ≥0∞} (hr : 1 < r) {k n : ℕ}
    (hk : 1 ≤ k) (hn : k ≤ n) :
    0 < (if r ≤ 2 then (r.toReal - 1) ^ ((k : ℝ) / 2) else 1) ∧
      (if r ≤ 2 then (r.toReal - 1) ^ ((k : ℝ) / 2) else 1) * Real.sqrt n ≤
        tailInfDist n k r (rademacherSum n) ∧
      tailInfDist n k r (rademacherSum n) ≤
        (if r ≤ 2 then 1 else (3 : ℝ) ^ k) * Real.sqrt n := by
  let r' : ℝ≥0∞ := (1 - r⁻¹)⁻¹
  have hconj : r.HolderConjugate r' := ENNReal.HolderConjugate.inv_one_sub_inv' hr.le
  have hr'_one : 1 ≤ r' := ENNReal.HolderConjugate.one_le r' r
  have hr'_top : r' ≠ ⊤ :=
    (ENNReal.HolderConjugate.ne_top_iff_ne_one r' r).mpr hr.ne'
  have hr'_pos : 0 < r'.toReal :=
    ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero r' r) hr'_top
  have hhalf_sub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
    refine ENNReal.sub_eq_of_eq_add (by norm_num) ?_
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  by_cases hr2 : r ≤ 2
  · have hr_top : r ≠ ⊤ := (hr2.trans_lt (by norm_num)).ne
    have hr1_real : 1 < r.toReal := by
      simpa using ENNReal.toReal_strict_mono hr_top hr
    have hr_pos : 0 < r.toReal := zero_lt_one.trans hr1_real
    have hr_sub_pos : 0 < r.toReal - 1 := sub_pos.mpr hr1_real
    have hc1_pos : 0 < (r.toReal - 1) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hr_sub_pos _
    have h2r' : 2 ≤ r' := by
      have hinv : r'⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := by
        rw [← ENNReal.HolderConjugate.one_sub_inv r r', ← hhalf_sub]
        exact tsub_le_tsub_left (ENNReal.inv_le_inv.mpr hr2) 1
      exact ENNReal.inv_le_inv.mp hinv
    have hr'2_real : 2 ≤ r'.toReal := by simpa using ENNReal.toReal_mono hr'_top h2r'
    have hr'_sub_eq : r'.toReal - 1 = (r.toReal - 1)⁻¹ := by
      have hreal := ENNReal.HolderConjugate.toReal_of_ne_top hr_top hr'_top (p := r) (q := r')
      have h1 : 1 / r.toReal + 1 / r'.toReal = 1 := by
        simpa [one_div] using hreal.inv_add_inv_eq_one
      field_simp [hr_pos.ne', hr'_pos.ne', hr_sub_pos.ne'] at h1 ⊢
      linarith
    have hM_le : momentCompConst 2 r' k ≤ (r.toReal - 1) ^ (-((k : ℝ) / 2)) := by
      refine momentCompConst_le_of_forall (Real.rpow_nonneg hr_sub_pos.le _) fun _ f hf ↦ ?_
      rw [cubeELpNorm_eq_cubeLpNorm (ENNReal.HolderConjugate.ne_zero r' r) hr'_top,
        cubeELpNorm_two_eq]
      refine (hf.cubeLpNorm_le_two hr'2_real).trans_eq ?_
      rw [hr'_sub_eq, Real.inv_rpow hr_sub_pos.le, Real.rpow_neg hr_sub_pos.le]
    have hlow : (r.toReal - 1) ^ ((k : ℝ) / 2) * Real.sqrt n ≤
        tailInfDist n k r (rademacherSum n) := by
      have hdual := tailInfDist_le_momentCompConst_mul (p := 2) (q := r') (p' := 2) (q' := r)
        (by norm_num) h2r' hr'_top hn (rademacherSum n)
      rw [tailInfDist_rademacherSum_two hk] at hdual
      have hmul := mul_le_mul_of_nonneg_left
        (hdual.trans (mul_le_mul_of_nonneg_right hM_le (tailInfDist_nonneg n k r _)))
        hc1_pos.le
      rwa [← mul_assoc, ← Real.rpow_add hr_sub_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
    have hupp : tailInfDist n k r (rademacherSum n) ≤ 1 * Real.sqrt n := by
      rw [one_mul, ← tailInfDist_rademacherSum_two (n := n) hk]
      exact tailInfDist_mono hr2 (rademacherSum n)
    simp only [hr2, ↓reduceIte]
    exact ⟨hc1_pos, hlow, hupp⟩
  · push Not at hr2
    have h2r : (2 : ℝ≥0∞) ≤ r := hr2.le
    have hr'2 : r' ≤ 2 := by
      have hinv : (2 : ℝ≥0∞)⁻¹ ≤ r'⁻¹ := by
        rw [← ENNReal.HolderConjugate.one_sub_inv r r', ← hhalf_sub]
        exact tsub_le_tsub_left (ENNReal.inv_le_inv.mpr h2r) 1
      exact ENNReal.inv_le_inv.mp hinv
    have hM_le : momentCompConst r' 2 k ≤ (3 : ℝ) ^ k := by
      refine momentCompConst_le_of_forall (by positivity) fun _ f hf ↦ ?_
      calc cubeELpNorm 2 f
          = cubeLpNorm 2 f := cubeELpNorm_two_eq f
        _ ≤ (3 : ℝ) ^ k * cubeLpNorm 1 f := hf.cubeLpNorm_two_le_one
        _ = (3 : ℝ) ^ k * cubeELpNorm 1 f := by rw [cubeELpNorm_one_eq_cubeLpNorm]
        _ ≤ (3 : ℝ) ^ k * cubeELpNorm r' f :=
            mul_le_mul_of_nonneg_left (cubeELpNorm_mono hr'_one f) (by positivity)
    have hlow : 1 * Real.sqrt n ≤ tailInfDist n k r (rademacherSum n) := by
      rw [one_mul, ← tailInfDist_rademacherSum_two (n := n) hk]
      exact tailInfDist_mono h2r (rademacherSum n)
    have hupp : tailInfDist n k r (rademacherSum n) ≤ (3 : ℝ) ^ k * Real.sqrt n := by
      have hdual := tailInfDist_le_momentCompConst_mul (p := r') (q := 2) (p' := r) (q' := 2)
        hr'_one hr'2 (by norm_num) hn (rademacherSum n)
      rw [tailInfDist_rademacherSum_two hk] at hdual
      exact hdual.trans (mul_le_mul_of_nonneg_right hM_le (Real.sqrt_nonneg n))
    simp only [not_le.mpr hr2, ↓reduceIte]
    exact ⟨one_pos, hlow, hupp⟩

end DualMomentComparison

/-! ### 2. Dual Hitczenko Formula (`thm:dual-hit`) -/

section DualHitczenko

/-- Dual Hitczenko expression
$|\mathbb{E} f| + \max_i |\widehat{f}(\{i\})| + \sqrt{(1 - r^{-1})_{\mathrm{real}}}
\bigl(\sum_i \widehat{f}(\{i\})^2\bigr)^{1/2}$. -/
def dualHitczenkoExpr (r : ℝ≥0∞) {n : ℕ} (f : Ω[Fin n] → ℝ) : ℝ :=
  |cubeExpect f| + ‖WithLp.toLp ⊤ (fun i : Fin n ↦ fourierCoeff f {i})‖ +
    Real.sqrt (1 - r⁻¹).toReal * Real.sqrt (∑ i : Fin n, fourierCoeff f {i} ^ 2)

/-- Definitional unfolding of `dualHitczenkoExpr`. -/
lemma dualHitczenkoExpr_def (r : ℝ≥0∞) {n : ℕ} (f : Ω[Fin n] → ℝ) :
    dualHitczenkoExpr r f =
      |cubeExpect f| + ‖WithLp.toLp ⊤ (fun i : Fin n ↦ fourierCoeff f {i})‖ +
        Real.sqrt (1 - r⁻¹).toReal * Real.sqrt (∑ i : Fin n, fourierCoeff f {i} ^ 2) :=
  rfl

/-- Nonnegativity of `dualHitczenkoExpr r f`. -/
lemma dualHitczenkoExpr_nonneg (r : ℝ≥0∞) {n : ℕ} (f : Ω[Fin n] → ℝ) :
    0 ≤ dualHitczenkoExpr r f := by
  rw [dualHitczenkoExpr_def]
  positivity

/-- For `1 ≤ n`, the `ℓ^∞` norm of `(fourierCoeff f {i})_{i : Fin n}` equals
`Finset.univ.sup' _ (fun i ↦ |fourierCoeff f {i}|)`. -/
theorem norm_toLp_top_fourierCoeff_eq_sup' {n : ℕ} (hn : 1 ≤ n) (f : Ω[Fin n] → ℝ) :
    ‖WithLp.toLp ⊤ (fun i : Fin n ↦ fourierCoeff f {i})‖ =
      (Finset.univ : Finset (Fin n)).sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        (fun i ↦ |fourierCoeff f {i}|) := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [PiLp.norm_eq_ciSup]
  refine le_antisymm (ciSup_le fun i ↦ ?_) (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · rw [PiLp.toLp_apply, Real.norm_eq_abs]
    exact Finset.le_sup' (fun j ↦ |fourierCoeff f {j}|) (Finset.mem_univ i)
  · have hle := le_ciSup
      (Finite.bddAbove_range fun j : Fin n ↦ ‖WithLp.toLp ⊤ (fun i ↦ fourierCoeff f {i}) j‖) i
    simpa only [PiLp.toLp_apply, Real.norm_eq_abs] using hle

/-- Explicit `Finset.sup'` form of `dualHitczenkoExpr r f` for `1 ≤ n`. -/
theorem dualHitczenkoExpr_eq_sup' (r : ℝ≥0∞) {n : ℕ} (hn : 1 ≤ n) (f : Ω[Fin n] → ℝ) :
    dualHitczenkoExpr r f =
      |cubeExpect f| +
        (Finset.univ : Finset (Fin n)).sup'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
          (fun i ↦ |fourierCoeff f {i}|) +
        Real.sqrt (1 - r⁻¹).toReal * Real.sqrt (∑ i : Fin n, fourierCoeff f {i} ^ 2) := by
  rw [dualHitczenkoExpr_def, norm_toLp_top_fourierCoeff_eq_sup' hn f]

/-- Explicit value of `(1 - r⁻¹).toReal` for `r = ⊤` and `1 ≤ r < ⊤`. -/
theorem one_sub_inv_toReal_eq {r : ℝ≥0∞} (hr : 1 ≤ r) :
    (1 - r⁻¹).toReal = if r = ⊤ then 1 else (r.toReal - 1) / r.toReal := by
  split_ifs with htop
  · subst htop; simp
  · have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 htop
    have hinv_le : r⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hr
    rw [ENNReal.toReal_sub_of_le hinv_le ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_inv]
    field_simp [hr_pos.ne']

private lemma degOne_rep {n : ℕ} {h : Ω[Fin n] → ℝ} (hh : h ∈ walshLowSubspace n 1) :
    h = fun x ↦ cubeExpect h + ∑ i : Fin n, fourierCoeff h {i} * σ (x i) := by
  classical
  have hdeg : HasFourierDegreeLE 1 h := (mem_walshLowSubspace_iff).mp hh
  ext x
  rw [eq_fourierTruncProj_of_hasFourierDegreeLE hdeg x, fourierTruncProj_def]
  have hsplit : Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ 1) =
      insert ∅ (Finset.univ.map ⟨fun i : Fin n ↦ ({i} : Finset (Fin n)),
        Finset.singleton_injective⟩) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hS
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩) <;> simp
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_map, walshChar_empty, mul_one,
    fourierCoeff_empty]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [walshChar_singleton]

private lemma cubeInner_degOne_eq_dotProduct {n : ℕ} (f : Ω[Fin n] → ℝ) (a₀ : ℝ) (a : Fin n → ℝ) :
    cubeInner f (fun x : Ω[Fin n] ↦ a₀ + ∑ i : Fin n, a i * σ (x i)) =
      dotProduct (Fin.cons (cubeExpect f) (fun i : Fin n ↦ fourierCoeff f {i}))
        (Fin.cons a₀ a) := by
  rw [cubeInner_add_right, cubeInner_def (g := fun _ ↦ a₀),
    show (fun x : Ω[Fin n] ↦ f x * a₀) = fun x ↦ a₀ * f x by funext x; ring,
    cubeExpect_smul, cubeInner_comm, cubeInner_rademacherLin,
    dotProduct, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma dualHitczenko_max_equiv {r r' : ℝ≥0∞} {n : ℕ} (hn : 1 ≤ n)
    (hr'_real : 1 ≤ r'.toReal) (hone_sub_eq : (1 - r⁻¹).toReal = 1 / r'.toReal)
    (f : Ω[Fin n] → ℝ) :
    let w : Fin (n + 1) → ℝ := Fin.cons (cubeExpect f) (fun i : Fin n ↦ fourierCoeff f {i})
    let M : ℝ := max ‖WithLp.toLp ⊤ w‖ (‖WithLp.toLp 2 w‖ / Real.sqrt r'.toReal)
    (1 / 3 : ℝ) * dualHitczenkoExpr r f ≤ M ∧ M ≤ dualHitczenkoExpr r f := by
  intro w M
  have hr'_pos : 0 < r'.toReal := zero_lt_one.trans_le hr'_real
  have hsqrt_r'_pos : 0 < Real.sqrt r'.toReal := Real.sqrt_pos.mpr hr'_pos
  refine ⟨?_, ?_⟩
  · have hA : |cubeExpect f| ≤ ‖WithLp.toLp ⊤ w‖ := by
      simpa [w, Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ⊤ w) 0
    have hB : ‖WithLp.toLp ⊤ (fun i : Fin n ↦ fourierCoeff f {i})‖ ≤ ‖WithLp.toLp ⊤ w‖ := by
      rw [norm_toLp_top_fourierCoeff_eq_sup' hn f]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      simpa [w, Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ⊤ w) i.succ
    have hC : Real.sqrt (1 - r⁻¹).toReal * Real.sqrt (∑ i : Fin n, fourierCoeff f {i} ^ 2) ≤
        ‖WithLp.toLp 2 w‖ / Real.sqrt r'.toReal := by
      rw [hone_sub_eq, one_div, Real.sqrt_inv, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ hsqrt_r'_pos.le
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_succ]
      simp only [w, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have hsum : dualHitczenkoExpr r f ≤ 3 * M := by
      rw [dualHitczenkoExpr_def]
      linarith [le_max_left ‖WithLp.toLp ⊤ w‖ (‖WithLp.toLp 2 w‖ / Real.sqrt r'.toReal),
        le_max_right ‖WithLp.toLp ⊤ w‖ (‖WithLp.toLp 2 w‖ / Real.sqrt r'.toReal)]
    linarith
  · rw [dualHitczenkoExpr_def]
    refine max_le ?_ ?_
    · rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun j ↦ ?_
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp only [w, Fin.cons_zero, Real.norm_eq_abs]
        linarith [norm_nonneg (WithLp.toLp ⊤ (fun i : Fin n ↦ fourierCoeff f {i})),
          mul_nonneg (Real.sqrt_nonneg (1 - r⁻¹).toReal)
            (Real.sqrt_nonneg (∑ i : Fin n, fourierCoeff f {i} ^ 2))]
      · have hle : |fourierCoeff f {i}| ≤
            ‖WithLp.toLp ⊤ (fun j : Fin n ↦ fourierCoeff f {j})‖ := by
          simpa [Real.norm_eq_abs] using
            PiLp.norm_apply_le (WithLp.toLp ⊤ (fun j : Fin n ↦ fourierCoeff f {j})) i
        simp only [w, Fin.cons_succ, Real.norm_eq_abs]
        linarith [abs_nonneg (cubeExpect f),
          mul_nonneg (Real.sqrt_nonneg (1 - r⁻¹).toReal)
            (Real.sqrt_nonneg (∑ j : Fin n, fourierCoeff f {j} ^ 2))]
    · rw [hone_sub_eq, one_div, Real.sqrt_inv, ← inv_mul_eq_div]
      have hL2 : ‖WithLp.toLp 2 w‖ ≤
          |cubeExpect f| + Real.sqrt (∑ i : Fin n, fourierCoeff f {i} ^ 2) := by
        rw [PiLp.norm_eq_of_L2, Fin.sum_univ_succ]
        simp only [w, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs]
        have hsq_le : cubeExpect f ^ 2 + ∑ i : Fin n, fourierCoeff f {i} ^ 2 ≤
            (|cubeExpect f| + Real.sqrt (∑ i : Fin n, fourierCoeff f {i} ^ 2)) ^ 2 := by
          have hnn : 0 ≤ ∑ i : Fin n, fourierCoeff f {i} ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          rw [add_sq, sq_abs, Real.sq_sqrt hnn]
          linarith [mul_nonneg (abs_nonneg (cubeExpect f)) (Real.sqrt_nonneg
            (∑ i : Fin n, fourierCoeff f {i} ^ 2))]
        exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
      have hinv_le : (Real.sqrt r'.toReal)⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]
        exact Or.inr (Real.one_le_sqrt.mpr hr'_real)
      calc (Real.sqrt r'.toReal)⁻¹ * ‖WithLp.toLp 2 w‖
          ≤ (Real.sqrt r'.toReal)⁻¹ *
              (|cubeExpect f| + Real.sqrt (∑ i : Fin n, fourierCoeff f {i} ^ 2)) :=
            mul_le_mul_of_nonneg_left hL2 (inv_nonneg.mpr hsqrt_r'_pos.le)
        _ = (Real.sqrt r'.toReal)⁻¹ * |cubeExpect f| +
              (Real.sqrt r'.toReal)⁻¹ * Real.sqrt (∑ i : Fin n, fourierCoeff f {i} ^ 2) :=
            mul_add _ _ _
        _ ≤ 1 * |cubeExpect f| +
              (Real.sqrt r'.toReal)⁻¹ * Real.sqrt (∑ i : Fin n, fourierCoeff f {i} ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)) le_rfl
        _ ≤ |cubeExpect f| + ‖WithLp.toLp ⊤ (fun i : Fin n ↦ fourierCoeff f {i})‖ +
              (Real.sqrt r'.toReal)⁻¹ * Real.sqrt (∑ i : Fin n, fourierCoeff f {i} ^ 2) := by
            linarith [norm_nonneg (WithLp.toLp ⊤ (fun i : Fin n ↦ fourierCoeff f {i}))]

/-- **Dual Hitczenko inequality (`thm:dual-hit`, `main.tex:154–159`)**: for all `1 < r ≤ ∞`,
`n ≥ 1`, and `f : (Fin n → Bool) → ℝ`, `tailInfDist n 1 r f` is equivalent to
`dualHitczenkoExpr r f` up to universal positive constants `1 / 5` and `218`. -/
theorem dual_hitczenko_bounds {r : ℝ≥0∞} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n)
    (f : Ω[Fin n] → ℝ) :
    (1 / 5 : ℝ) * dualHitczenkoExpr r f ≤ tailInfDist n 1 r f ∧
      tailInfDist n 1 r f ≤ 218 * dualHitczenkoExpr r f := by
  let r' : ℝ≥0∞ := (1 - r⁻¹)⁻¹
  have hconj : r.HolderConjugate r' := ENNReal.HolderConjugate.inv_one_sub_inv' hr.le
  have hr'_one : 1 ≤ r' := ENNReal.HolderConjugate.one_le r' r
  have hr'_top : r' ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one r' r).mpr hr.ne'
  have hr'_real : 1 ≤ r'.toReal := by simpa using ENNReal.toReal_mono hr'_top hr'_one
  have hr'_pos : 0 < r'.toReal := zero_lt_one.trans_le hr'_real
  have hsqrt_r'_pos : 0 < Real.sqrt r'.toReal := Real.sqrt_pos.mpr hr'_pos
  have hone_sub_eq : (1 - r⁻¹).toReal = 1 / r'.toReal := by
    rw [ENNReal.HolderConjugate.one_sub_inv r r', ENNReal.toReal_inv, one_div]
  let w : Fin (n + 1) → ℝ := Fin.cons (cubeExpect f) (fun i : Fin n ↦ fourierCoeff f {i})
  let hfun : (Fin (n + 1) → ℝ) → (Ω[Fin n] → ℝ) :=
    fun y x ↦ y 0 + ∑ i : Fin n, y i.succ * σ (x i)
  have hfun_mem (y : Fin (n + 1) → ℝ) : hfun y ∈ walshLowSubspace n 1 := by
    rw [mem_walshLowSubspace_iff]
    exact (hasFourierDegreeLE_const 1 (y 0)).add (hasFourierDegreeLE_rademacherLin _)
  have hfun_norm (y : Fin (n + 1) → ℝ) :
      cubeELpNorm r' (hfun y) = TauCeti.rademacherMomentKhintchine r'.toReal y := by
    have heq := cubeELpNorm_affine_rademacher_eq_rademacherMoment hr'_one hr'_top (y 0)
      (Fin.tail y)
    rw [Fin.tail_def] at heq
    have hcons : Fin.cons (y 0) (fun i : Fin n ↦ y i.succ) = y := by
      rw [← Fin.tail_def, Fin.cons_self_tail]
    rw [hcons] at heq
    exact heq
  have hfun_dot (y : Fin (n + 1) → ℝ) :
      cubeInner f (hfun y) = dotProduct w y := by
    have heq := cubeInner_degOne_eq_dotProduct f (y 0) (Fin.tail y)
    rw [Fin.tail_def] at heq
    have hcons : Fin.cons (y 0) (fun i : Fin n ↦ y i.succ) = y := by
      rw [← Fin.tail_def, Fin.cons_self_tail]
    rw [hcons] at heq
    exact heq
  let S_K : Set ℝ := {v : ℝ | ∃ z : Fin (n + 1) → ℝ,
    TauCeti.seqKFunctional 1 2 (Real.sqrt r'.toReal) z ≤ 1 ∧ v = |dotProduct w z|}
  have hS_K_eq :
      sSup S_K = max ‖WithLp.toLp ⊤ w‖ (‖WithLp.toLp 2 w‖ / Real.sqrt r'.toReal) :=
    TauCeti.sSup_abs_dotProduct_seqKFunctional_eq_max
      (p₀ := 1) (p₁ := 2) (q₀ := ⊤) (q₁ := 2) hsqrt_r'_pos w
  have hS_K_ne : S_K.Nonempty :=
    ⟨0, 0, by simp [TauCeti.seqKFunctional_zero hsqrt_r'_pos.le], by simp⟩
  have hS_K_bdd : BddAbove S_K := by
    refine ⟨max ‖WithLp.toLp ⊤ w‖ (‖WithLp.toLp 2 w‖ / Real.sqrt r'.toReal), ?_⟩
    rintro v ⟨z, hz, rfl⟩
    exact (TauCeti.abs_dotProduct_le_max_mul_seqKFunctional (p₀ := 1) (p₁ := 2) (q₀ := ⊤) (q₁ := 2)
      hsqrt_r'_pos w z).trans (mul_le_of_le_one_right (le_max_of_le_left (norm_nonneg _)) hz)
  obtain ⟨hM_low0, hM_upp0⟩ := dualHitczenko_max_equiv hn hr'_real hone_sub_eq f
  have hM_low : (1 / 3 : ℝ) * dualHitczenkoExpr r f ≤ sSup S_K := hS_K_eq ▸ hM_low0
  have hM_upp : sSup S_K ≤ dualHitczenkoExpr r f := hS_K_eq ▸ hM_upp0
  have htail_eq := tailInfDist_eq_sSup_cubeInner n 1 (r := r') (s := r) f
  let S_T : Set ℝ :=
    {v : ℝ | ∃ h ∈ walshLowSubspace n 1, cubeELpNorm r' h ≤ 1 ∧ v = |cubeInner f h|}
  have hS_T_ne : S_T.Nonempty := ⟨0, 0, (walshLowSubspace n 1).zero_mem, by simp, by simp⟩
  have hS_T_bdd : BddAbove S_T := by
    refine ⟨tailInfDist n 1 r f, ?_⟩
    rintro v ⟨h, hh, hh_norm, rfl⟩
    rw [le_tailInfDist_iff]; intro g hg
    rw [cubeInner_sub_walshTail hg hh]
    exact (abs_cubeInner_le_cubeELpNorm_mul (r := r) (s := r') (f - g) h).trans
      ((mul_le_mul_of_nonneg_left hh_norm (cubeELpNorm_nonneg r _)).trans_eq (mul_one _))
  have hlow_T : (1 / Real.sqrt 2) * sSup S_K ≤ tailInfDist n 1 r f := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.mpr two_pos), htail_eq]
    refine csSup_le hS_K_ne ?_
    rintro v ⟨z, hz, rfl⟩
    have hhit := (TauCeti.hitczenko_rademacherMoment_bounds hr'_real z).2.2
    have hr_bound : TauCeti.rademacherMomentKhintchine r'.toReal z ≤ Real.sqrt 2 :=
      hhit.trans ((mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg 2)).trans_eq (mul_one _))
    let z' : Fin (n + 1) → ℝ := (Real.sqrt 2)⁻¹ • z
    have hnorm_z' : cubeELpNorm r' (hfun z') ≤ 1 := by
      rw [hfun_norm]
      change TauCeti.rademacherMomentKhintchine r'.toReal (fun i ↦ (Real.sqrt 2)⁻¹ • z i) ≤ 1
      rw [TauCeti.rademacherMoment_smul_khintchine hr'_pos, Real.norm_of_nonneg (by positivity)]
      rw [← div_eq_inv_mul, div_le_one (Real.sqrt_pos.mpr two_pos)]
      exact hr_bound
    have hmem : |cubeInner f (hfun z')| ∈ S_T := ⟨hfun z', hfun_mem z', hnorm_z', rfl⟩
    have hle := le_csSup hS_T_bdd hmem
    have hdot_z' : |cubeInner f (hfun z')| = |dotProduct w z| / Real.sqrt 2 := by
      rw [hfun_dot, dotProduct_smul, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr two_pos)), inv_mul_eq_div]
    rwa [hdot_z', div_le_iff₀ (Real.sqrt_pos.mpr two_pos)] at hle
  have hupp_T : tailInfDist n 1 r f ≤ 218 * sSup S_K := by
    rw [htail_eq]
    refine csSup_le hS_T_ne ?_
    rintro v ⟨h, hh, hh_norm, rfl⟩
    let y : Fin (n + 1) → ℝ := Fin.cons (cubeExpect h) (fun i : Fin n ↦ fourierCoeff h {i})
    have hy_eq : h = hfun y := by
      rw [degOne_rep hh]
      ext x
      simp [hfun, y]
    have hhit := (TauCeti.hitczenko_rademacherMoment_bounds hr'_real y).2.1
    rw [TauCeti.hitczenkoLowerConst_def] at hhit
    have hK_le : TauCeti.seqKFunctional 1 2 (Real.sqrt r'.toReal) y ≤ 218 := by
      have hmom : TauCeti.rademacherMomentKhintchine r'.toReal y ≤ 1 := by
        rwa [← hfun_norm, ← hy_eq]
      linarith
    let y' : Fin (n + 1) → ℝ := (218 : ℝ)⁻¹ • y
    have hy'_K : TauCeti.seqKFunctional 1 2 (Real.sqrt r'.toReal) y' ≤ 1 := by
      rw [TauCeti.seqKFunctional_smul hsqrt_r'_pos.le, abs_of_pos (by norm_num)]
      linarith
    have hle := le_csSup hS_K_bdd ⟨y', hy'_K, rfl⟩
    have hval : |dotProduct w y'| = |cubeInner f h| / 218 := by
      rw [dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (by norm_num), inv_mul_eq_div,
        ← hfun_dot, ← hy_eq]
    rw [hval, div_le_iff₀ (by norm_num)] at hle
    linarith
  have h5 : (1 / 5 : ℝ) ≤ (1 / Real.sqrt 2) * (1 / 3) := by
    have hsqrt2 : Real.sqrt 2 < 5 / 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [one_div_mul_one_div, one_div_le_one_div (by norm_num) (by positivity)]
    linarith
  refine ⟨?_, hupp_T.trans (mul_le_mul_of_nonneg_left hM_upp (by norm_num))⟩
  calc (1 / 5 : ℝ) * dualHitczenkoExpr r f
      ≤ (1 / Real.sqrt 2 * (1 / 3)) * dualHitczenkoExpr r f :=
        mul_le_mul_of_nonneg_right h5 (dualHitczenkoExpr_nonneg r f)
    _ = (1 / Real.sqrt 2) * ((1 / 3) * dualHitczenkoExpr r f) := by ring
    _ ≤ (1 / Real.sqrt 2) * sSup S_K :=
        mul_le_mul_of_nonneg_left hM_low (by positivity)
    _ ≤ tailInfDist n 1 r f := hlow_T

end DualHitczenko

/-! ### 3. Holmstedt `(2, ⊤)` Formula (`eq:ele`) -/

section HolmstedtTwoTop

/-- Identification of the explicit Holmstedt `(2, ⊤)` minimum expression for nonnegative
`a : Fin n → ℝ` with `TauCeti.holmstedtTwoTopMin k a`. -/
theorem holmstedtTwoTop_eq_min (k : ℕ) {n : ℕ} {a : Fin n → ℝ} (ha0 : ∀ i, 0 ≤ a i) :
    (Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty (fun r ↦
      Real.sqrt (∑ i : Fin n, if (i : ℕ) < (r : ℕ) then a i ^ 2 else 0) +
        (k : ℝ) * (if h : (r : ℕ) < n then a ⟨r, h⟩ else 0)) =
      TauCeti.holmstedtTwoTopMin (k : ℝ) a := by
  rw [TauCeti.holmstedtTwoTopMin_def]
  congr 1
  ext r
  congr 2
  split_ifs with h
  · rw [abs_of_nonneg (ha0 ⟨r, h⟩)]
  · rfl

/-- **Holmstedt `(2, ⊤)` equivalence (`eq:ele`, `main.tex:181–185`)**: for antitone nonnegative
`a : Fin n → ℝ` and `k : ℕ`, the explicit minimum expression is universally equivalent (with
constants `1 / 2` and `1`) to `TauCeti.seqKFunctional 2 ⊤ k a`. -/
theorem holmstedtTwoTop_equiv_seqKFunctional (k : ℕ) {n : ℕ} {a : Fin n → ℝ}
    (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) :
    (1 / 2 : ℝ) * (Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty (fun r ↦
      Real.sqrt (∑ i : Fin n, if (i : ℕ) < (r : ℕ) then a i ^ 2 else 0) +
        (k : ℝ) * (if h : (r : ℕ) < n then a ⟨r, h⟩ else 0)) ≤
      TauCeti.seqKFunctional 2 ⊤ (k : ℝ) a ∧
    TauCeti.seqKFunctional 2 ⊤ (k : ℝ) a ≤
      (Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty (fun r ↦
        Real.sqrt (∑ i : Fin n, if (i : ℕ) < (r : ℕ) then a i ^ 2 else 0) +
          (k : ℝ) * (if h : (r : ℕ) < n then a ⟨r, h⟩ else 0)) := by
  rw [holmstedtTwoTop_eq_min k ha0]
  exact TauCeti.holmstedtTwoTopMin_equiv_seqKFunctional (Nat.cast_nonneg k) ha ha0

/-- Permutation invariance of `TauCeti.seqKFunctional 2 ⊤ (k : ℝ)` under coordinate
equivalences `e : Fin n ≃ Fin n`. -/
theorem seqKFunctional_two_top_comp_equiv (k : ℕ) {n : ℕ} (e : Fin n ≃ Fin n) (a : Fin n → ℝ) :
    TauCeti.seqKFunctional 2 ⊤ (k : ℝ) (a ∘ e) = TauCeti.seqKFunctional 2 ⊤ (k : ℝ) a :=
  TauCeti.seqKFunctional_comp_equiv (Nat.cast_nonneg k) e a

end HolmstedtTwoTop

/-! ### 4. Active Joint Non-Vacuity Witnesses on `Fin 3 → Bool` -/

section Witnesses

/-- Active non-vacuity witness for `prop:dual-mom` on `Fin 3 → Bool` at `p = 2, q = 4, k = 1`:
`f(x) = 1 + χ_{0}(x)` has `tailInfDist 3 1 2 f = √2 > 0`, `1 ≤ tailInfDist 3 1 (4 / 3) f ≤ √2`,
and `tailInfDist 3 1 2 f ≤ momentCompConst 2 4 1 * tailInfDist 3 1 (4 / 3) f`. -/
theorem prop_dual_mom_fin_three_witness :
    let f : Ω[Fin 3] → ℝ := fun x ↦ 1 + walshChar ({0} : Finset (Fin 3)) x
    tailInfDist 3 1 2 f = Real.sqrt 2 ∧
      1 ≤ tailInfDist 3 1 (4 / 3) f ∧
      tailInfDist 3 1 (4 / 3) f ≤ tailInfDist 3 1 2 f ∧
      tailInfDist 3 1 2 f ≤ momentCompConst 2 4 1 * tailInfDist 3 1 (4 / 3) f := by
  intro f
  have hf_mem : f ∈ walshLowSubspace 3 1 :=
    (walshLowSubspace 3 1).add_mem (hasFourierDegreeLE_const 1 1)
      (hasFourierDegreeLE_walshChar (by simp))
  have hf2_sq : cubeELpNorm 2 f ^ 2 = 2 := by
    have hf_eq : f = fun x ↦ (1 : ℝ) + ∑ i : Fin 3, (if i = 0 then (1 : ℝ) else 0) * σ (x i) := by
      ext x; simp [f, walshChar_singleton]
    rw [cubeELpNorm_two_sq, hf_eq, cubeExpect_affine_sq]; norm_num
  have hdist2 : tailInfDist 3 1 2 f = Real.sqrt 2 := by
    refine le_antisymm ((tailInfDist_le_cubeELpNorm 3 1 2 f).trans_eq ?_) ?_
    · rw [← Real.sqrt_sq (cubeELpNorm_nonneg 2 f), hf2_sq]
    · rw [le_tailInfDist_iff]; intro g hg
      have horth : cubeInner f g = 0 := by
        rw [cubeInner_comm]
        exact cubeInner_eq_zero_of_mem_walshTailSubspace_of_mem_walshLowSubspace hg hf_mem
      have hsq : Real.sqrt 2 ^ 2 ≤ cubeELpNorm 2 (f - g) ^ 2 := by
        rw [cubeELpNorm_two_sq, Real.sq_sqrt zero_le_two]
        have hfun : (fun x : Ω[Fin 3] ↦ (f - g) x ^ 2) =
            fun x ↦ f x ^ 2 - 2 * (f x * g x) + g x ^ 2 := by
          ext x; change (f x - g x) ^ 2 = _; ring
        rw [hfun, cubeExpect_add, cubeExpect_sub, cubeExpect_smul, ← cubeInner_def, horth,
          mul_zero, sub_zero, ← cubeELpNorm_two_sq, hf2_sq]
        exact le_add_of_nonneg_right (cubeExpect_nonneg fun x ↦ sq_nonneg (g x))
      calc Real.sqrt 2
          = Real.sqrt (Real.sqrt 2 ^ 2) := (Real.sqrt_sq (Real.sqrt_nonneg 2)).symm
        _ ≤ Real.sqrt (cubeELpNorm 2 (f - g) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = cubeELpNorm 2 (f - g) := Real.sqrt_sq (cubeELpNorm_nonneg 2 _)
  have hp4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  have hq43 : (4 : ℝ≥0∞) / 3 = ENNReal.ofReal (4 / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have h1_le_43 : (1 : ℝ≥0∞) ≤ 4 / 3 := by
    rw [hq43, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hconj4 : (4 : ℝ≥0∞).HolderConjugate (4 / 3) := by
    rw [ENNReal.holderConjugate_iff, hq43, hp4,
      ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hf_exp : cubeExpect f = 1 := by
    change cubeExpect (fun x ↦ 1 + walshChar ({0} : Finset (Fin 3)) x) = 1
    rw [cubeExpect_add, cubeExpect_const, cubeExpect_walshChar]
    simp
  have hdist43_ge : 1 ≤ tailInfDist 3 1 (4 / 3) f := by
    rw [le_tailInfDist_iff]; intro g hg
    have hg0 : cubeExpect g = 0 := by simpa only [fourierCoeff_empty] using hg ∅ (by decide)
    calc (1 : ℝ)
        = |cubeExpect (fun x ↦ f x - g x)| := by
          rw [cubeExpect_sub, hf_exp, hg0, sub_zero]; norm_num
      _ ≤ cubeExpect (fun x ↦ |f x - g x|) := abs_cubeExpect_le _
      _ = cubeELpNorm 1 (f - g) := (cubeELpNorm_one_eq _).symm
      _ ≤ cubeELpNorm (4 / 3) (f - g) := cubeELpNorm_mono h1_le_43 _
  have hrev := tailInfDist_dual_reverse (p := 2) (q := 4) (p' := 2) (q' := 4 / 3)
    (by norm_num) 3 1 f
  have hfwd := tailInfDist_le_momentCompConst_mul (p := 2) (q := 4) (p' := 2) (q' := 4 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by decide : 1 ≤ 3) f
  exact ⟨hdist2, hdist43_ge, hrev, hfwd⟩

/-- Active non-vacuity witness for `thm:dual-hit` on `Fin 3 → Bool` at `r = 3` for
`f(x) = 1 + 2 * σ(x 0) - σ(x 1) + 3 * σ(x 0) * σ(x 1) * σ(x 2)`:
`dualHitczenkoExpr 3 f = 3 + √(2 / 3) * √5`, `1 ≤ tailInfDist 3 1 3 f`, and the two-sided
`dual_hitczenko_bounds` hold with strictly positive terms. -/
theorem dual_hitczenko_fin_three_witness :
    let f : Ω[Fin 3] → ℝ := fun x ↦
      1 + 2 * σ (x 0) - σ (x 1) + 3 * σ (x 0) * σ (x 1) * σ (x 2)
    dualHitczenkoExpr 3 f = 3 + Real.sqrt (2 / 3) * Real.sqrt 5 ∧
      1 ≤ tailInfDist 3 1 3 f ∧
      (1 / 5 : ℝ) * dualHitczenkoExpr 3 f ≤ tailInfDist 3 1 3 f ∧
      tailInfDist 3 1 3 f ≤ 218 * dualHitczenkoExpr 3 f := by
  intro f
  have hf_walsh : f = fun x ↦
      1 + 2 * walshChar ({0} : Finset (Fin 3)) x - walshChar ({1} : Finset (Fin 3)) x +
        3 * walshChar ({0, 1, 2} : Finset (Fin 3)) x := by
    ext x
    have h012 : walshChar ({0, 1, 2} : Finset (Fin 3)) x = σ (x 0) * σ (x 1) * σ (x 2) := by
      rw [walshChar_def, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton, mul_assoc]
    rw [walshChar_singleton, walshChar_singleton, h012]
    dsimp [f]; ring
  have hcoeff (S : Finset (Fin 3)) :
      fourierCoeff f S = (if ∅ = S then (1 : ℝ) else 0) +
        2 * (if ({0} : Finset (Fin 3)) = S then 1 else 0) -
        (if ({1} : Finset (Fin 3)) = S then 1 else 0) +
        3 * (if ({0, 1, 2} : Finset (Fin 3)) = S then 1 else 0) := by
    rw [hf_walsh]
    rw [fourierCoeff_add, fourierCoeff_sub, fourierCoeff_add, fourierCoeff_const,
      fourierCoeff_smul, fourierCoeff_smul, fourierCoeff_walshChar, fourierCoeff_walshChar,
      fourierCoeff_walshChar]
    simp [Finset.nonempty_iff_ne_empty, eq_comm]
  have hE : cubeExpect f = 1 := by
    rw [← fourierCoeff_empty, hcoeff]
    have hne : (({0} : Finset (Fin 3)) ≠ ∅) ∧ (({1} : Finset (Fin 3)) ≠ ∅) ∧
        (({0, 1, 2} : Finset (Fin 3)) ≠ ∅) := by decide
    simp [hne]
  have hc0 : fourierCoeff f {0} = 2 := by
    rw [hcoeff]
    have hne : ((∅ : Finset (Fin 3)) ≠ {0}) ∧ (({1} : Finset (Fin 3)) ≠ {0}) ∧
        (({0, 1, 2} : Finset (Fin 3)) ≠ {0}) := by decide
    simp [hne]
  have hc1 : fourierCoeff f {1} = -1 := by
    rw [hcoeff]
    have hne : ((∅ : Finset (Fin 3)) ≠ {1}) ∧ (({0} : Finset (Fin 3)) ≠ {1}) ∧
        (({0, 1, 2} : Finset (Fin 3)) ≠ {1}) := by decide
    simp [hne]
  have hc2 : fourierCoeff f {2} = 0 := by
    rw [hcoeff]
    have hne : ((∅ : Finset (Fin 3)) ≠ {2}) ∧ (({0} : Finset (Fin 3)) ≠ {2}) ∧
        (({1} : Finset (Fin 3)) ≠ {2}) ∧ (({0, 1, 2} : Finset (Fin 3)) ≠ {2}) := by decide
    simp [hne]
  have hsup : ‖WithLp.toLp ⊤ (fun i : Fin 3 ↦ fourierCoeff f {i})‖ = 2 := by
    rw [norm_toLp_top_fourierCoeff_eq_sup' (by decide)]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i
      · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hc0]; norm_num
      · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, hc1]; norm_num
      · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hc2]; norm_num
    · have hle := Finset.le_sup'
        (fun i : Fin 3 ↦ |fourierCoeff f {i}|) (Finset.mem_univ (0 : Fin 3))
      rwa [hc0, abs_of_pos (by norm_num)] at hle
  have hsq : ∑ i : Fin 3, fourierCoeff f {i} ^ 2 = 5 := by
    rw [Fin.sum_univ_three, hc0, hc1, hc2]; norm_num
  have hinv3 : (1 - (3 : ℝ≥0∞)⁻¹).toReal = 2 / 3 := by
    rw [one_sub_inv_toReal_eq (by norm_num)]
    norm_num
  have hexpr : dualHitczenkoExpr 3 f = 3 + Real.sqrt (2 / 3) * Real.sqrt 5 := by
    rw [dualHitczenkoExpr_def, hE, hsup, hsq, hinv3]
    norm_num
  have hdist_ge : 1 ≤ tailInfDist 3 1 3 f := by
    rw [le_tailInfDist_iff]; intro g hg
    have hg0 : cubeExpect g = 0 := by simpa only [fourierCoeff_empty] using hg ∅ (by decide)
    calc (1 : ℝ)
        = |cubeExpect (fun x ↦ f x - g x)| := by rw [cubeExpect_sub, hE, hg0, sub_zero]; norm_num
      _ ≤ cubeExpect (fun x ↦ |f x - g x|) := abs_cubeExpect_le _
      _ = cubeELpNorm 1 (f - g) := (cubeELpNorm_one_eq _).symm
      _ ≤ cubeELpNorm 3 (f - g) := cubeELpNorm_mono (by norm_num) _
  have hbounds := dual_hitczenko_bounds (r := 3) (by norm_num) (by decide : 1 ≤ 3) f
  exact ⟨hexpr, hdist_ge, hbounds.1, hbounds.2⟩

end Witnesses

end BooleanFunction.WalshTail
