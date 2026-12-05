module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijun Fang, Fang-Wei Fu, Bin Chen, Shu-Tao
   Xia, "Singleton-Optimal LRCs and Perfect LRCs via Cyclic and Constacyclic Codes",
   arXiv:2303.06287 (v1), https://arxiv.org/abs/2303.06287. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.06287/README.md.
-/

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import PaperLib.InformationTheory.LocallyRepairableCode.DualCheckLocality
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Foundational LRC Definitions and Polynomial Descent (`arXiv:2303.06287v1`, Sections 1–2)

This module formalizes the Singleton-type bound, Singleton-optimal locally repairable codes, and
polynomial generator/reciprocal constructions from Sections 1 and 2 of Weijun Fang, Fang-Wei Fu,
Bin Chen, and Shu-Tao Xia, *Singleton-Optimal LRCs and Perfect LRCs via Cyclic and Constacyclic
Codes* (`arXiv:2303.06287v1`), under standard Lean axioms on canonical `TauCeti` and `PaperLib`
coding-theory carriers.

## Main declarations

* `Papers.arxiv_2303_06287.singleton_type_bound_ceil`,
  `Papers.arxiv_2303_06287.singleton_type_bound`
* `Papers.arxiv_2303_06287.IsSingletonOptimalLRCAt`,
  `Papers.arxiv_2303_06287.singleton_optimal_rate_eq`,
  `Papers.arxiv_2303_06287.rateCounterexampleCode`,
  `Papers.arxiv_2303_06287.exists_singletonOptimalLRCAt_rate_ne_unscaled`
* `Papers.arxiv_2303_06287.monicReciprocal`,
  `Papers.arxiv_2303_06287.mem_range_algebraMap_iff_pow_card_eq_self`,
  `Papers.arxiv_2303_06287.descendToBase`,
  `Papers.arxiv_2303_06287.genPolyOfRoots`

## Source correspondence

* Section 1, Equation (1) (`\label{singleton}`, lines 76–79): `singleton_type_bound_ceil`,
  `singleton_type_bound`.
* Section 1, Definition 1 (Singleton-optimal LRCs, lines 82–84): `IsSingletonOptimalLRCAt` (built
  on `TauCeti.IsSingletonOptimalLRC` and `TauCeti.IsOptimalLRC`).
* Section 1, inline rate identity (line 86): `singleton_optimal_rate_eq` and counterexample
  `exists_singletonOptimalLRCAt_rate_ne_unscaled`.
* Section 2, Definition 3 (`\label{def1}`, lines 131–133) and Definition 4 (lines 139–141):
  reused directly from `TauCeti.IsConstacyclicCode`, `TauCeti.IsCyclicCode`,
  `TauCeti.cyclicCodeOfGenPoly`, and `TauCeti.finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C`,
  together with Frobenius root-set descent `genPolyOfRoots`.
* Section 2, reciprocal polynomial definitions (lines 142–143): `Polynomial.reverse` and
  `monicReciprocal`.
-/

public section

namespace Papers.arxiv_2303_06287

open Finset Polynomial TauCeti

/-! ### Section 1: Singleton-Type Bound and Singleton-Optimal LRCs -/

section SingletonOptimalDefs

variable {F : Type*} [Field F] [DecidableEq F]

/-- Gopalan–Huang–Simitci–Yekhanin Singleton-type bound in rational ceiling form: for any nonzero
linear code `C : LinearCode F (Fin n)` of locality `r ≥ 1`,
$d(C) \le n + 2 - \dim_F(C) - \lceil \dim_F(C) / r \rceil$. -/
theorem singleton_type_bound_ceil {n : ℕ} {C : LinearCode F (Fin n)} {r : ℕ}
    (hC : C ≠ ⊥) (hr : 1 ≤ r) (hloc : HasLocality (C : Set (Fin n → F)) r) :
    (C : Set (Fin n → F)).hammingMinDist ≤
      n + 2 - Module.finrank F C - ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ := by
  simpa only [Fintype.card_fin] using hammingMinDist_le_singletonLRCBound hC hr hloc

/-- Gopalan–Huang–Simitci–Yekhanin Singleton-type bound in natural-number division form: for any
linear code `C : LinearCode F (Fin n)` with `1 ≤ dim_F(C)` and bounded dual-check locality
`1 ≤ r`, $d(C) \le n + 2 - k - \lfloor (k + r - 1) / r \rfloor$. -/
theorem singleton_type_bound {n : ℕ} {C : LinearCode F (Fin n)} {r : ℕ}
    (hk : 1 ≤ Module.finrank F C) (hr : 1 ≤ r) (hloc : HasBoundedLocality C r) :
    (C : Set (Fin n → F)).hammingMinDist ≤
      n + 2 - Module.finrank F C - (Module.finrank F C + r - 1) / r := by
  simpa only [Fintype.card_fin] using hammingMinDist_le_singleton_lrc_bound hk hr hloc

/-- A linear code `C : LinearCode F (Fin n)` is a Singleton-optimal `(n, k, d; r)`-LRC if it has
dimension `k`, minimum Hamming distance `d`, and satisfies `TauCeti.IsSingletonOptimalLRC C r`. -/
def IsSingletonOptimalLRCAt {n : ℕ} (C : LinearCode F (Fin n)) (k d r : ℕ) : Prop :=
  Module.finrank F C = k ∧
    (C : Set (Fin n → F)).hammingMinDist = d ∧
    IsSingletonOptimalLRC C r

/-- Definitional expansion of `IsSingletonOptimalLRCAt`. -/
theorem isSingletonOptimalLRCAt_def {n : ℕ} (C : LinearCode F (Fin n)) (k d r : ℕ) :
    IsSingletonOptimalLRCAt C k d r =
      (Module.finrank F C = k ∧
        (C : Set (Fin n → F)).hammingMinDist = d ∧
        IsSingletonOptimalLRC C r) := by
  rfl

/-- Logical characterization of `IsSingletonOptimalLRCAt`. -/
@[simp, grind =]
theorem isSingletonOptimalLRCAt_iff {n : ℕ} {C : LinearCode F (Fin n)} {k d r : ℕ} :
    IsSingletonOptimalLRCAt C k d r ↔
      Module.finrank F C = k ∧
        (C : Set (Fin n → F)).hammingMinDist = d ∧
        IsSingletonOptimalLRC C r := by
  rfl

/-- Equivalence of `IsSingletonOptimalLRCAt` with `TauCeti.IsOptimalLRC` together with explicit
dimension `k` and minimum distance `d`. -/
theorem isSingletonOptimalLRCAt_iff_isOptimalLRC {n : ℕ} {C : LinearCode F (Fin n)}
    {k d r : ℕ} :
    IsSingletonOptimalLRCAt C k d r ↔
      Module.finrank F C = k ∧
        (C : Set (Fin n → F)).hammingMinDist = d ∧
        IsOptimalLRC C r := by
  rw [isSingletonOptimalLRCAt_iff, isSingletonOptimalLRC_iff_isOptimalLRC]

/-- Parameter-explicit characterization of `IsSingletonOptimalLRCAt`: `Module.finrank F C = k`,
`(C : Set (Fin n → F)).hammingMinDist = d`, `1 ≤ k`, `1 ≤ r`, `HasBoundedLocality C r`, and
`d + k + (k + r - 1) / r = n + 2`. -/
theorem isSingletonOptimalLRCAt_iff_eq {n : ℕ} {C : LinearCode F (Fin n)} {k d r : ℕ} :
    IsSingletonOptimalLRCAt C k d r ↔
      Module.finrank F C = k ∧
        (C : Set (Fin n → F)).hammingMinDist = d ∧
        1 ≤ k ∧ 1 ≤ r ∧ HasBoundedLocality C r ∧
        d + k + (k + r - 1) / r = n + 2 := by
  rw [isSingletonOptimalLRCAt_iff, isSingletonOptimalLRC_iff, Fintype.card_fin]
  constructor
  · rintro ⟨rfl, rfl, hk, hr, hloc, heq⟩
    exact ⟨rfl, rfl, hk, hr, hloc, heq⟩
  · rintro ⟨rfl, rfl, hk, hr, hloc, heq⟩
    exact ⟨rfl, rfl, hk, hr, hloc, heq⟩

/-- If `C` is a Singleton-optimal `(n, k, d; r)`-LRC with `0 < n` and `r ∣ k`, then its code rate
satisfies $\frac{k}{n} = \frac{r}{r + 1}\left(1 - \frac{d - 2}{n}\right)$. -/
theorem singleton_optimal_rate_eq {n k d r : ℕ} {C : LinearCode F (Fin n)}
    (hopt : IsSingletonOptimalLRCAt C k d r) (hn : 0 < n) (hdvd : r ∣ k) :
    (k : ℚ) / (n : ℚ) = (r : ℚ) / ((r : ℚ) + 1) * (1 - ((d : ℚ) - 2) / (n : ℚ)) := by
  rcases isSingletonOptimalLRCAt_iff_eq.mp hopt with ⟨_, _, _, hr, _, hsum⟩
  obtain ⟨m, rfl⟩ := hdvd
  have hceil : (r * m + r - 1) / r = m := by
    have h1 : r * m + r - 1 = r * m + (r - 1) := by omega
    rw [h1, Nat.mul_add_div hr, Nat.div_eq_of_lt (by omega), add_zero]
  rw [hceil] at hsum
  have hsumQ : (d : ℚ) + (r : ℚ) * (m : ℚ) + (m : ℚ) = (n : ℚ) + 2 := by
    exact_mod_cast hsum
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hr1Q : (r : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  rw [one_sub_div hnQ, div_mul_div_comm, div_eq_div_iff hnQ (mul_ne_zero hr1Q hnQ)]
  have h1 : (r : ℚ) * (m : ℚ) * ((r : ℚ) + 1) = (r : ℚ) * ((n : ℚ) - ((d : ℚ) - 2)) := by
    nlinarith
  calc
    ((r : ℚ) * (m : ℚ)) * (((r : ℚ) + 1) * (n : ℚ)) =
        ((r : ℚ) * (m : ℚ) * ((r : ℚ) + 1)) * (n : ℚ) := by ring
    _ = (r : ℚ) * ((n : ℚ) - ((d : ℚ) - 2)) * (n : ℚ) := by rw [h1]

end SingletonOptimalDefs

section RateCounterexample

/-- Binary linear code of length `6`, dimension `2`, minimum distance `4`, and locality `1`
spanned by `(1, 1, 0, 0, 1, 1)` and `(0, 0, 1, 1, 1, 1)` over `ZMod 2`. -/
def rateCounterexampleCode : LinearCode (ZMod 2) (Fin 6) :=
  Submodule.span (ZMod 2)
    {![1, 1, 0, 0, 1, 1], ![0, 0, 1, 1, 1, 1]}

/-- Definitional expansion of `rateCounterexampleCode`. -/
theorem rateCounterexampleCode_def :
    rateCounterexampleCode =
      Submodule.span (ZMod 2) {![1, 1, 0, 0, 1, 1], ![0, 0, 1, 1, 1, 1]} := by
  rfl

private lemma mem_rateCounterexampleCode_iff (v : Fin 6 → ZMod 2) :
    v ∈ rateCounterexampleCode ↔
      ∃ a b : ZMod 2, v = a • (![1, 1, 0, 0, 1, 1] : Fin 6 → ZMod 2) +
        b • (![0, 0, 1, 1, 1, 1] : Fin 6 → ZMod 2) := by
  rw [rateCounterexampleCode_def, Set.pair_comm, Submodule.mem_span_insert]
  refine ⟨fun ⟨b, z, hz, hv⟩ ↦ ?_, fun ⟨a, b, hv⟩ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨a, b, by rw [hv, add_comm]⟩
  · exact ⟨b, a • ![1, 1, 0, 0, 1, 1], Submodule.mem_span_singleton.mpr ⟨a, rfl⟩,
      by rw [hv, add_comm]⟩

/-- Concrete binary Singleton-optimal `(6, 2, 4; 1)`-LRC witnessing that when `r ∣ k` and `d > 2`,
the unscaled expression `(r : ℚ) / (r + 1) - (d - 2) / n` does not equal `(k : ℚ) / n`. -/
theorem exists_singletonOptimalLRCAt_rate_ne_unscaled :
    IsSingletonOptimalLRCAt rateCounterexampleCode 2 4 1 ∧
      (1 : ℕ) ∣ 2 ∧
      ((2 : ℚ) / (6 : ℚ)) ≠ (1 : ℚ) / ((1 : ℚ) + 1) - ((4 : ℚ) - 2) / (6 : ℚ) := by
  classical
  let _ : Fintype rateCounterexampleCode := Fintype.ofFinite _
  have hcard : Fintype.card rateCounterexampleCode = 4 := by
    let g₁ : Fin 6 → ZMod 2 := ![1, 1, 0, 0, 1, 1]
    let g₂ : Fin 6 → ZMod 2 := ![0, 0, 1, 1, 1, 1]
    let φ : ZMod 2 × ZMod 2 → rateCounterexampleCode := fun p ↦
      ⟨p.1 • g₁ + p.2 • g₂, (mem_rateCounterexampleCode_iff _).mpr ⟨p.1, p.2, rfl⟩⟩
    have hbij : Function.Bijective φ := by
      refine ⟨fun p q hpq ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
      · have hval := congrArg Subtype.val hpq
        have h0 := congrFun hval 0
        have h2 := congrFun hval 2
        simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, g₁, g₂,
          Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          mul_one, mul_zero, add_zero, zero_add] at h0 h2
        exact Prod.ext h0 h2
      · obtain ⟨a, b, rfl⟩ := (mem_rateCounterexampleCode_iff v).mp hv
        exact ⟨(a, b), rfl⟩
    rw [← Fintype.card_of_bijective hbij, Fintype.card_prod, ZMod.card]
  have hfin : Module.finrank (ZMod 2) rateCounterexampleCode = 2 := by
    have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := rateCounterexampleCode)
    rw [hcard, ZMod.card] at hpow
    exact Nat.pow_right_injective (by decide : 1 < 2) hpow.symm
  have hwt_ge : ∀ v ∈ rateCounterexampleCode, v ≠ 0 → 4 ≤ hammingNorm v := by
    intro v hv hne
    obtain ⟨a, b, rfl⟩ := (mem_rateCounterexampleCode_iff v).mp hv
    fin_cases a <;> fin_cases b
    · exact absurd (by decide) hne
    · decide
    · decide
    · decide
  have hg₁_mem : (![1, 1, 0, 0, 1, 1] : Fin 6 → ZMod 2) ∈ rateCounterexampleCode :=
    (mem_rateCounterexampleCode_iff _).mpr ⟨1, 0, by simp⟩
  have hg₁_ne : (![1, 1, 0, 0, 1, 1] : Fin 6 → ZMod 2) ≠ 0 := by decide
  have hdist : (rateCounterexampleCode : Set (Fin 6 → ZMod 2)).hammingMinDist = 4 := by
    apply le_antisymm
    · have hle := Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem rateCounterexampleCode)
        hg₁_mem hg₁_ne
      have hwt1 : hammingNorm (![1, 1, 0, 0, 1, 1] : Fin 6 → ZMod 2) = 4 := by decide
      omega
    · have hnt : (rateCounterexampleCode : Set (Fin 6 → ZMod 2)).Nontrivial :=
        ⟨0, Submodule.zero_mem _, _, hg₁_mem, hg₁_ne.symm⟩
      obtain ⟨x, hx, y, hy, hxy, hd⟩ :=
        (rateCounterexampleCode : Set (Fin 6 → ZMod 2)).exists_hammingDist_eq_hammingMinDist hnt
      rw [← hd, hammingDist_eq_hammingNorm_sub]
      exact hwt_ge (x - y) (Submodule.sub_mem _ hx hy) (sub_ne_zero.mpr hxy)
  have hloc : HasBoundedLocality rateCounterexampleCode 1 := by
    rw [hasBoundedLocality_iff]
    let h₀₁ : Fin 6 → ZMod 2 := ![1, 1, 0, 0, 0, 0]
    let h₂₃ : Fin 6 → ZMod 2 := ![0, 0, 1, 1, 0, 0]
    let h₄₅ : Fin 6 → ZMod 2 := ![0, 0, 0, 0, 1, 1]
    have hdual : ∀ h ∈ ({h₀₁, h₂₃, h₄₅} : Set (Fin 6 → ZMod 2)),
        h ∈ Submodule.euclideanDual rateCounterexampleCode := by
      intro h hh
      rw [Submodule.mem_euclideanDual]
      intro v hv
      obtain ⟨a, b, rfl⟩ := (mem_rateCounterexampleCode_iff v).mp hv
      rcases hh with rfl | rfl | rfl <;> fin_cases a <;> fin_cases b <;> decide
    intro i
    fin_cases i
    · exact ⟨h₀₁, hdual h₀₁ (.inl rfl), by decide, by decide⟩
    · exact ⟨h₀₁, hdual h₀₁ (.inl rfl), by decide, by decide⟩
    · exact ⟨h₂₃, hdual h₂₃ (.inr (.inl rfl)), by decide, by decide⟩
    · exact ⟨h₂₃, hdual h₂₃ (.inr (.inl rfl)), by decide, by decide⟩
    · exact ⟨h₄₅, hdual h₄₅ (.inr (.inr rfl)), by decide, by decide⟩
    · exact ⟨h₄₅, hdual h₄₅ (.inr (.inr rfl)), by decide, by decide⟩
  refine ⟨isSingletonOptimalLRCAt_iff_eq.mpr ⟨hfin, hdist, by decide, by decide, hloc, by decide⟩,
    one_dvd 2, ?_⟩
  norm_num

end RateCounterexample

/-! ### Section 2: Monic Reciprocal Polynomials and Frobenius Root-Set Descent -/

section PolynomialDefs

/-- Normalized reciprocal polynomial $\overline{f}(x) = f(0)^{-1} \widetilde{f}(x)$, where
$\widetilde{f}(x) = x^{\deg f} f(x^{-1})$ is `f.reverse` and $f(0)$ is `f.coeff 0`. -/
noncomputable def monicReciprocal {F : Type*} [Field F] (f : F[X]) : F[X] :=
  C (f.coeff 0)⁻¹ * f.reverse

/-- Definitional equation for `monicReciprocal`. -/
theorem monicReciprocal_def {F : Type*} [Field F] (f : F[X]) :
    monicReciprocal f = C (f.coeff 0)⁻¹ * f.reverse := by
  rfl

/-- Constant coefficient of `monicReciprocal f`. -/
@[simp, grind =]
theorem coeff_zero_monicReciprocal {F : Type*} [Field F] (f : F[X]) :
    (monicReciprocal f).coeff 0 = (f.coeff 0)⁻¹ * f.leadingCoeff := by
  rw [monicReciprocal_def, coeff_C_mul, coeff_zero_reverse]

/-- When `f.coeff 0 ≠ 0`, `monicReciprocal f` is monic. -/
theorem monic_monicReciprocal {F : Type*} [Field F] {f : F[X]} (hf0 : f.coeff 0 ≠ 0) :
    (monicReciprocal f).Monic := by
  have htrail : f.trailingCoeff = f.coeff 0 := by
    rw [Polynomial.trailingCoeff, Polynomial.natTrailingDegree_eq_zero.mpr (.inr hf0)]
  rw [Monic.def, monicReciprocal_def, leadingCoeff_mul, leadingCoeff_C,
    reverse_leadingCoeff, htrail, inv_mul_cancel₀ hf0]

/-- In any extension field `K` of a finite field `F` of cardinality `Fintype.card F`, an element
`z : K` lies in the image of `algebraMap F K` if and only if `z ^ Fintype.card F = z`. -/
theorem mem_range_algebraMap_iff_pow_card_eq_self {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] (z : K) :
    z ∈ (algebraMap F K).range ↔ z ^ Fintype.card F = z := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    rw [← map_pow, FiniteField.pow_card]
  · intro hz
    let P : K[X] := X ^ Fintype.card F - X
    have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
    have hP_deg : P.natDegree = Fintype.card F := by
      dsimp only [P]
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow _
      · rw [natDegree_X, natDegree_X_pow]
        exact hq1
    have hP_ne : P ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hP_deg
      omega
    have hsub : ((algebraMap F K).range : Set K) ⊆ P.rootSet K := by
      rintro w ⟨x, rfl⟩
      rw [mem_rootSet_of_ne hP_ne, aeval_def, eval₂_sub, eval₂_X_pow, eval₂_X, ← map_pow,
        FiniteField.pow_card, sub_self]
    have hcard_range : ((algebraMap F K).range : Set K).ncard = Fintype.card F := by
      rw [RingHom.coe_range, Set.ncard_range_of_injective (algebraMap F K).injective,
        Nat.card_eq_fintype_card]
    have hcard_le : (P.rootSet K).ncard ≤ Fintype.card F :=
      (ncard_rootSet_le P K).trans hP_deg.le
    have heq_set : ((algebraMap F K).range : Set K) = P.rootSet K :=
      Set.eq_of_subset_of_ncard_le hsub (by linarith) (rootSet_finite P K)
    have hz_root : z ∈ P.rootSet K := by
      rw [mem_rootSet_of_ne hP_ne]
      simp [P, hz]
    rwa [← heq_set] at hz_root

/-- Preimage of an element `z : K` under `algebraMap F K` when `z ∈ (algebraMap F K).range`,
defaulting to `0` outside `(algebraMap F K).range`. -/
noncomputable def descendToBase (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    (z : K) : F := by
  classical
  exact if h : z ∈ (algebraMap F K).range then h.choose else 0

/-- If `z ∈ (algebraMap F K).range`, then `algebraMap F K (descendToBase F z) = z`. -/
@[simp, grind =]
theorem algebraMap_descendToBase {F K : Type*} [Field F] [Field K] [Algebra F K] {z : K}
    (hz : z ∈ (algebraMap F K).range) :
    algebraMap F K (descendToBase F z) = z := by
  classical
  simp only [descendToBase, hz, ↓reduceDIte]
  exact hz.choose_spec

/-- If `z ^ Fintype.card F = z`, then `algebraMap F K (descendToBase F z) = z`. -/
theorem algebraMap_descendToBase_of_pow_card_eq {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] {z : K} (hz : z ^ Fintype.card F = z) :
    algebraMap F K (descendToBase F z) = z :=
  algebraMap_descendToBase ((mem_range_algebraMap_iff_pow_card_eq_self z).mpr hz)

/-- Polynomial $g(x) = \prod_{a \in S} (x - a)$ descended coefficient-by-coefficient to $F[X]$ from
a finite root set $S \subseteq K$. Whenever $S$ is closed under the $|F|$-power Frobenius map,
`(genPolyOfRoots F S).map (algebraMap F K)` equals $\prod_{a \in S} (X - C a)$. -/
noncomputable def genPolyOfRoots (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    (S : Finset K) : F[X] :=
  let P : K[X] := ∏ a ∈ S, (X - C a)
  ∑ i ∈ P.support, monomial i (descendToBase F (P.coeff i))

/-- Definitional equation for `genPolyOfRoots`. -/
theorem genPolyOfRoots_def (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    (S : Finset K) :
    genPolyOfRoots F S =
      ∑ i ∈ (∏ a ∈ S, (X - C a)).support,
        monomial i (descendToBase F ((∏ a ∈ S, (X - C a)).coeff i)) := by
  rfl

/-- If a finite root set `S : Finset K` is closed under $a \mapsto a^{|F|}$, then every coefficient
of $\prod_{a \in S} (X - C a)$ lies in `(algebraMap F K).range` and
`(genPolyOfRoots F S).map (algebraMap F K) = ∏ a ∈ S, (X - C a)`. -/
theorem map_genPolyOfRoots_of_mapsTo_pow {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] {S : Finset K}
    (hS : ∀ a ∈ S, a ^ Fintype.card F ∈ S) :
    (genPolyOfRoots F S).map (algebraMap F K) = ∏ a ∈ S, (X - C a) := by
  classical
  rcases CharP.exists F with ⟨p, _⟩
  have hcharK : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  have hp_prime : Nat.Prime p := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨s, _, hcard⟩ := FiniteField.card F p
  let φ : K →+* K := iterateFrobenius K p s
  have hφ_apply : ∀ z : K, φ z = z ^ Fintype.card F := fun z ↦ by
    change iterateFrobenius K p s z = z ^ Fintype.card F
    rw [iterateFrobenius_def, hcard]
  have hφ_inj_on : Set.InjOn φ (S : Set K) := fun _ _ _ _ hab ↦ φ.injective hab
  have hbij : Finset.image φ S = S := by
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
    · rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
      rw [hφ_apply]
      exact hS a ha
    · rw [Finset.card_image_of_injOn hφ_inj_on]
  let P : K[X] := ∏ a ∈ S, (X - C a)
  have hP_map : P.map φ = P := by
    dsimp only [P]
    rw [Polynomial.map_prod]
    have hfactor : ∀ a ∈ S, (X - C a : K[X]).map φ = X - C (φ a) := fun a _ ↦ by
      simp
    have himg :=
      Finset.prod_image (f := fun a : K ↦ (X - C a : K[X])) (s := S) (g := φ)
        (fun a ha b hb hab ↦ hφ_inj_on ha hb hab)
    rw [Finset.prod_congr rfl hfactor, ← himg, hbij]
  have hcoeff_pow : ∀ i : ℕ, (P.coeff i) ^ Fintype.card F = P.coeff i := fun i ↦ by
    rw [← hφ_apply, ← coeff_map, hP_map]
  rw [genPolyOfRoots_def, Polynomial.map_sum]
  have hterm : ∀ i ∈ P.support,
      (monomial i (descendToBase F (P.coeff i))).map (algebraMap F K) =
        monomial i (P.coeff i) := fun i _ ↦ by
    rw [map_monomial, algebraMap_descendToBase_of_pow_card_eq (hcoeff_pow i)]
  rw [Finset.sum_congr rfl hterm]
  exact (as_sum_support P).symm

/-- When `S` is closed under $a \mapsto a^{|F|}$, `genPolyOfRoots F S` is monic. -/
theorem monic_genPolyOfRoots {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] {S : Finset K}
    (hS : ∀ a ∈ S, a ^ Fintype.card F ∈ S) :
    (genPolyOfRoots F S).Monic := by
  have hmap : ((genPolyOfRoots F S).map (algebraMap F K)).Monic := by
    rw [map_genPolyOfRoots_of_mapsTo_pow hS]
    exact monic_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
  rw [Monic.def, ← (algebraMap F K).injective.eq_iff, map_one,
    ← leadingCoeff_map_of_injective (algebraMap F K).injective]
  exact hmap

/-- When `S` is closed under $a \mapsto a^{|F|}$, `(genPolyOfRoots F S).natDegree = S.card`. -/
theorem natDegree_genPolyOfRoots {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] {S : Finset K}
    (hS : ∀ a ∈ S, a ^ Fintype.card F ∈ S) :
    (genPolyOfRoots F S).natDegree = S.card := by
  rw [← natDegree_map_eq_of_injective (algebraMap F K).injective,
    map_genPolyOfRoots_of_mapsTo_pow hS,
    natDegree_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a]
  simp

/-- When `S` is closed under $a \mapsto a^{|F|}$, `aeval z (genPolyOfRoots F S) = 0` holds if and
only if `z ∈ S`. -/
theorem aeval_genPolyOfRoots_eq_zero_iff {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] {S : Finset K}
    (hS : ∀ a ∈ S, a ^ Fintype.card F ∈ S) (z : K) :
    aeval z (genPolyOfRoots F S) = 0 ↔ z ∈ S := by
  rw [aeval_def, ← eval_map, map_genPolyOfRoots_of_mapsTo_pow hS, eval_prod,
    Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- If `S : Finset K` is closed under $a \mapsto a^{|F|}$ and every `a ∈ S` satisfies
`a ^ n = algebraMap F K μ`, then `genPolyOfRoots F S` divides `X ^ n - C μ` in `F[X]`. -/
theorem genPolyOfRoots_dvd_X_pow_sub_C {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] {S : Finset K} {n : ℕ} {μ : F}
    (hS : ∀ a ∈ S, a ^ Fintype.card F ∈ S)
    (hroots : ∀ a ∈ S, a ^ n = algebraMap F K μ) :
    genPolyOfRoots F S ∣ X ^ n - C μ := by
  rw [← map_dvd_map' (algebraMap F K), map_genPolyOfRoots_of_mapsTo_pow hS,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ ?_) (fun a ha ↦ ?_)
  · exact pairwise_coprime_X_sub_C Function.injective_id hab
  · rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, hroots a ha, sub_self]

end PolynomialDefs

end Papers.arxiv_2303_06287
