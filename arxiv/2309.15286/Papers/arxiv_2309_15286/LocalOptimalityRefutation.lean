module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gollapudi, Sepideh Mahabadi,
   Varun Sivashankar, "Composable Coresets for Determinant Maximization: Greedy is Almost
   Optimal", arXiv:2309.15286, https://arxiv.org/abs/2309.15286. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_15286.Defs
import PaperLib.LinearAlgebra.Matrix.WalshHadamard
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Refutations of Local Optimality (Theorem 5, Claims 7–8) and Offline Greedy Bound (Theorem 10)

Provides unconditional, `0`-sorry disproofs under standard Lean axioms for four key compiled
claims in Gollapudi, Mahabadi, and Sivashankar (`arXiv:2309.15286`):

1. **Claim 8 (, `main.tex:398-403`)** (`refute_zero_claim`):
   At `k = 3`, `d = 3`, `i = 0` (1-based `i = 1`), the 4-point set
   `v₁ = (1, 0, 0)`, `v₂ = (-9/10, 1/10, 0)`, `v₃ = (-9/10, -9/100, 1/100)`,
   `v₄ = (9/10, 9/100, 9/1000)` has a strict unique greedy sequence `(v₁, v₂, v₃)` with
   `v₄' = 0`, yet `vol(w₂, w₃, w₄) = 3.249 · ∏‖vⱼ'‖ > (1 + √3) · ∏‖vⱼ'‖`.
2. **Theorem 5 (, `main.tex:253-258`)** (`refute_local_optimality_theorem`):
   The same 4-point set in `ℝ³` satisfies all standing hypotheses (`1 ≤ k ≤ d`, `0 < maxDet k P`,
   strict unique greedy output `V` with `0 < finsetVol V`), yet swapping `v₁` for `v₄` multiplies
   the volume by `3.249 > 1 + √3`.
3. **Claim 7 (, `main.tex:303-308`)** (`refute_nonzero_claim`):
   Embedding the same vectors into `ℝ⁴` with `v₄ = (9/10, 9/100, 9/1000, 1/10000)` gives
   `v₄' = (0, 0, 0, 1/10000) ≠ 0`, a strict unique greedy sequence `(v₁, v₂, v₃)`, and
   `vol(w₂, w₃, w₄) > 3.249 · ∏‖vⱼ'‖ > √4 · ∏‖vⱼ'‖`.
4. **Theorem 10 (`main.tex:501-506`)** (`refute_greedy_offline_approx_theorem`):
   At `k = 8`, `d = 8`, combining scaled standard basis vectors `vⱼ = 100⁻ʲ eⱼ` with the
   Sylvester–Hadamard rows `uᵣ = ∑ⱼ (99/100) (H₃)ᵣⱼ 100⁻ʲ eⱼ` gives a 16-point set whose
   unique strict greedy output has volume `100⁻²⁸`, whereas `maxVol 8 P ≥ (99/100)⁸ · 4096 · 100⁻²⁸`
   exceeds `∏_{i=2}^8 (1 + √i) · 100⁻²⁸`.

## Main definitions

- `coordPrefixSubspace`: coordinate prefix subspace `{x ∈ ℝ^d | ∀ j ≥ m, x j = 0}`.

## Main results

- `starProjection_coordPrefixSubspace` and `infDist_coordPrefixSubspace_sq`: exact projection
  and distance formulas onto `coordPrefixSubspace`.
- `span_eq_coordPrefixSubspace_of_lowerTriangular`: lower-triangular families with nonzero
  diagonal span `coordPrefixSubspace`.
- `refute_zero_claim`, `refute_local_optimality_theorem`, `refute_nonzero_claim`,
  `refute_greedy_offline_approx_theorem`: public disproof theorems under standard Lean axioms.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2309_15286

section CoordPrefixSubspace

/-- Subspace of `ℝ^d` spanned by the first `m` coordinate axes: `{x | ∀ j, m ≤ j → x j = 0}`. -/
def coordPrefixSubspace (d m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := {x | ∀ j : Fin d, m ≤ j.val → x j = 0}
  add_mem' {x y} hx hy j hj := by simp [hx j hj, hy j hj]
  zero_mem' j _ := by simp
  smul_mem' c {x} hx j hj := by simp [hx j hj]

/-- Membership characterization for `coordPrefixSubspace`. -/
theorem mem_coordPrefixSubspace_iff {d m : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ coordPrefixSubspace d m ↔ ∀ j : Fin d, m ≤ j.val → x j = 0 :=
  Iff.rfl

/-- Explicit orthogonal projection onto `coordPrefixSubspace d m`: zero out coordinates `≥ m`. -/
theorem starProjection_coordPrefixSubspace (d m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (coordPrefixSubspace d m).starProjection x =
      WithLp.toLp 2 (fun j : Fin d ↦ if j.val < m then x j else 0) := by
  let y : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun j : Fin d ↦ if j.val < m then x j else 0)
  have hy_mem : y ∈ coordPrefixSubspace d m := by
    rw [mem_coordPrefixSubspace_iff]
    intro j hj
    have hnot : ¬ j.val < m := not_lt.mpr hj
    simp [y, hnot]
  have hxy_orth : x - y ∈ (coordPrefixSubspace d m)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro z hz
    rw [mem_coordPrefixSubspace_iff] at hz
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PiLp.sub_apply, y]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hlt : j.val < m
    · simp [hlt]
    · have hge : m ≤ j.val := not_lt.mp hlt
      simp [hz j hge]
  have hproj : (coordPrefixSubspace d m).starProjection (x - y) = 0 :=
    (coordPrefixSubspace d m).starProjection_apply_eq_zero_iff.mpr hxy_orth
  have hfix : (coordPrefixSubspace d m).starProjection y = y :=
    Submodule.starProjection_eq_self_iff.mpr hy_mem
  have hdecomp : x = (x - y) + y := (sub_add_cancel x y).symm
  conv_lhs => rw [hdecomp]
  rw [map_add, hproj, hfix, zero_add]

/-- Squared distance from `x : ℝ^d` to `coordPrefixSubspace d m` equals the sum of squares of
coordinates `j ≥ m`. -/
theorem infDist_coordPrefixSubspace_sq (d m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist x (coordPrefixSubspace d m : Set (EuclideanSpace ℝ (Fin d))) ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ m ≤ j.val), (x j) ^ 2 := by
  rw [infDist_submodule_eq_norm_sub_starProjection, starProjection_coordPrefixSubspace,
    EuclideanSpace.norm_sq_eq]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ m ≤ j.val)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ m ≤ j.val),
      ‖(x - WithLp.toLp 2 (fun j : Fin d ↦ if j.val < m then x j else 0)) j‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hlt : j.val < m := not_le.mp (Finset.mem_filter.mp hj).2
    simp [hlt]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hge : m ≤ j.val := (Finset.mem_filter.mp hj).2
  have hnot : ¬ j.val < m := not_lt.mpr hge
  simp [hnot]

/-- A lower-triangular family `v : Fin m → ℝ^d` (`m ≤ d`) with nonzero diagonal entries spans
`coordPrefixSubspace d m`. -/
theorem span_eq_coordPrefixSubspace_of_lowerTriangular {d m : ℕ} (hm : m ≤ d)
    (v : Fin m → EuclideanSpace ℝ (Fin d))
    (hzero : ∀ i : Fin m, ∀ j : Fin d, i.val < j.val → v i j = 0)
    (hdiag : ∀ i : Fin m, v i ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ ≠ 0) :
    Submodule.span ℝ (Set.range v) = coordPrefixSubspace d m := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_coordPrefixSubspace_iff]
    intro j hj
    exact hzero i j (lt_of_lt_of_le i.isLt hj)
  · -- First show every axis vector `e_t` (`t < m`) lies in `span(range v)` by strong induction.
    have he_mem : ∀ t : ℕ, (ht : t < m) →
        EuclideanSpace.single ⟨t, lt_of_lt_of_le ht hm⟩ (1 : ℝ) ∈
          Submodule.span ℝ (Set.range v) := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht
        let it : Fin m := ⟨t, ht⟩
        let jt : Fin d := ⟨t, lt_of_lt_of_le ht hm⟩
        have hv_decomp : v it =
            (∑ l : Fin t,
              v it ⟨l.val, lt_of_lt_of_le (lt_trans l.isLt ht) hm⟩ •
                EuclideanSpace.single ⟨l.val, lt_of_lt_of_le (lt_trans l.isLt ht) hm⟩ (1 : ℝ)) +
            v it jt • EuclideanSpace.single jt (1 : ℝ) := by
          ext r
          change (v it).ofLp r =
            ((∑ l : Fin t,
              v it ⟨l.val, lt_of_lt_of_le (lt_trans l.isLt ht) hm⟩ •
                EuclideanSpace.single (⟨l.val, lt_of_lt_of_le (lt_trans l.isLt ht) hm⟩ : Fin d)
                  (1 : ℝ)) +
            v it jt • EuclideanSpace.single jt (1 : ℝ)).ofLp r
          rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
          have hterm : ∀ l : Fin t,
              (v it ⟨l.val, lt_of_lt_of_le (lt_trans l.isLt ht) hm⟩ •
                EuclideanSpace.single (⟨l.val, lt_of_lt_of_le (lt_trans l.isLt ht) hm⟩ : Fin d)
                  (1 : ℝ)).ofLp r =
              if r = ⟨l.val, lt_of_lt_of_le (lt_trans l.isLt ht) hm⟩ then
                v it ⟨l.val, lt_of_lt_of_le (lt_trans l.isLt ht) hm⟩
              else 0 := by
            intro l
            simp [EuclideanSpace.single]
          have hjt_term : (v it jt • EuclideanSpace.single jt (1 : ℝ)).ofLp r =
              if r = jt then v it jt else 0 := by
            simp [EuclideanSpace.single]
          simp_rw [hterm, hjt_term]
          by_cases hlt : r.val < t
          · have hne : r ≠ jt := fun h ↦ by
              have := congrArg Fin.val h; dsimp [jt] at this; omega
            simp only [hne, ↓reduceIte, add_zero]
            symm
            rw [Finset.sum_eq_single ⟨r.val, hlt⟩]
            · simp
            · intro l _ hl
              have hneq : r ≠ ⟨l.val, lt_of_lt_of_le (lt_trans l.isLt ht) hm⟩ := fun h ↦
                hl (Fin.ext (by simpa using (congrArg Fin.val h).symm))
              simp [hneq]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · by_cases heq : r.val = t
            · have hrjt : r = jt := Fin.ext heq
              subst hrjt
              simp only [↓reduceIte]
              have hsum0 : ∑ l : Fin t,
                  (if jt = ⟨l.val, lt_of_lt_of_le (lt_trans l.isLt ht) hm⟩ then
                    v it ⟨l.val, lt_of_lt_of_le (lt_trans l.isLt ht) hm⟩ else 0) = 0 := by
                refine Finset.sum_eq_zero fun l _ ↦ ?_
                have hneq : jt ≠ ⟨l.val, lt_of_lt_of_le (lt_trans l.isLt ht) hm⟩ := fun h ↦ by
                  have : t = l.val := congrArg Fin.val h
                  omega
                simp [hneq]
              rw [hsum0, zero_add]
            · have hgt : t < r.val := by omega
              have hne : r ≠ jt := fun h ↦ heq (congrArg Fin.val h)
              simp only [hne, ↓reduceIte, add_zero]
              rw [hzero it r hgt]
              symm
              refine Finset.sum_eq_zero fun l _ ↦ ?_
              have hneq : r ≠ ⟨l.val, lt_of_lt_of_le (lt_trans l.isLt ht) hm⟩ := fun h ↦ by
                have : r.val = l.val := congrArg Fin.val h
                omega
              simp [hneq]
        have hsum_mem :
            (∑ l : Fin t,
              v it ⟨l.val, lt_of_lt_of_le (lt_trans l.isLt ht) hm⟩ •
                EuclideanSpace.single ⟨l.val, lt_of_lt_of_le (lt_trans l.isLt ht) hm⟩ (1 : ℝ)) ∈
              Submodule.span ℝ (Set.range v) :=
          Submodule.sum_mem _ fun l _ ↦
            Submodule.smul_mem _ _ (ih l.val l.isLt (lt_trans l.isLt ht))
        have hvit_mem : v it ∈ Submodule.span ℝ (Set.range v) :=
          Submodule.subset_span ⟨it, rfl⟩
        have hdiag_smul : v it jt • EuclideanSpace.single jt (1 : ℝ) ∈
            Submodule.span ℝ (Set.range v) := by
          have hsub : v it -
              (∑ l : Fin t,
                v it ⟨l.val, lt_of_lt_of_le (lt_trans l.isLt ht) hm⟩ •
                  EuclideanSpace.single ⟨l.val, lt_of_lt_of_le (lt_trans l.isLt ht) hm⟩ (1 : ℝ)) =
              v it jt • EuclideanSpace.single jt (1 : ℝ) := by
            nth_rw 1 [hv_decomp]
            exact add_sub_cancel_left _ _
          rw [← hsub]
          exact Submodule.sub_mem _ hvit_mem hsum_mem
        have hinv := Submodule.smul_mem _ (v it jt)⁻¹ hdiag_smul
        rw [smul_smul, inv_mul_cancel₀ (hdiag it), one_smul] at hinv
        exact hinv
    intro x hx
    rw [mem_coordPrefixSubspace_iff] at hx
    have hx_eq : x = ∑ l : Fin m,
        x ⟨l.val, lt_of_lt_of_le l.isLt hm⟩ •
          EuclideanSpace.single ⟨l.val, lt_of_lt_of_le l.isLt hm⟩ (1 : ℝ) := by
      ext r
      change x.ofLp r =
        (∑ l : Fin m,
          x ⟨l.val, lt_of_lt_of_le l.isLt hm⟩ •
            EuclideanSpace.single ⟨l.val, lt_of_lt_of_le l.isLt hm⟩ (1 : ℝ)).ofLp r
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      have hterm : ∀ l : Fin m,
          (x ⟨l.val, lt_of_lt_of_le l.isLt hm⟩ •
            EuclideanSpace.single ⟨l.val, lt_of_lt_of_le l.isLt hm⟩ (1 : ℝ)).ofLp r =
          if r = ⟨l.val, lt_of_lt_of_le l.isLt hm⟩ then
            x ⟨l.val, lt_of_lt_of_le l.isLt hm⟩
          else 0 := by
        intro l
        simp [EuclideanSpace.single]
      simp_rw [hterm]
      by_cases hlt : r.val < m
      · symm
        rw [Finset.sum_eq_single ⟨r.val, hlt⟩]
        · simp
        · intro l _ hl
          have hneq : r ≠ ⟨l.val, lt_of_lt_of_le l.isLt hm⟩ := fun h ↦
            hl (Fin.ext (by simpa using (congrArg Fin.val h).symm))
          simp [hneq]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [hx r (not_lt.mp hlt)]
        symm
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hneq : r ≠ ⟨l.val, lt_of_lt_of_le l.isLt hm⟩ := fun h ↦ by
          have : r.val = l.val := congrArg Fin.val h
          omega
        simp [hneq]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (he_mem l.val l.isLt)

end CoordPrefixSubspace

/-! ### Counterexample for Claim 8 and Theorem 5 -/

section ZeroClaimAndLocalOptimality

private noncomputable def ce3Vec : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![(1 : ℝ), 0, 0]
  | 1 => WithLp.toLp 2 ![-(9 / 10 : ℝ), 1 / 10, 0]
  | 2 => WithLp.toLp 2 ![-(9 / 10 : ℝ), -(9 / 100), 1 / 100]
  | 3 => WithLp.toLp 2 ![(9 / 10 : ℝ), 9 / 100, 9 / 1000]

private lemma ce3Vec_injective : Function.Injective ce3Vec := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hij
    simp [ce3Vec] at h; norm_num at h
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hij
    simp [ce3Vec] at h; norm_num at h
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hij
    simp [ce3Vec] at h; norm_num at h
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hij
    simp [ce3Vec] at h; norm_num at h
  · rfl
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hij
    simp [ce3Vec] at h; norm_num at h
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hij
    simp [ce3Vec] at h; norm_num at h
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hij
    simp [ce3Vec] at h; norm_num at h
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hij
    simp [ce3Vec] at h; norm_num at h
  · rfl
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hij
    simp [ce3Vec] at h; norm_num at h
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hij
    simp [ce3Vec] at h; norm_num at h
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hij
    simp [ce3Vec] at h; norm_num at h
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hij
    simp [ce3Vec] at h; norm_num at h
  · rfl

private lemma ce3_prefixSpan_eq (t : ℕ) (ht : t ≤ 3) :
    prefixSpan ce3Vec t = coordPrefixSubspace 3 t := by
  rw [prefixSpan_eq_span]
  have hmin : min t 4 = t := Nat.min_eq_left (by omega)
  let f : Fin t → EuclideanSpace ℝ (Fin 3) := fun j ↦ ce3Vec ⟨j.val, by omega⟩
  have hrange :
      Set.range (fun j : Fin (min t 4) ↦ ce3Vec ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right _ _)⟩) =
        Set.range f := by
    ext x
    simp only [Set.mem_range, f]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨⟨j.val, by omega⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨⟨j.val, by omega⟩, rfl⟩
  rw [hrange]
  apply span_eq_coordPrefixSubspace_of_lowerTriangular ht f
  · intro i j hij
    have hi : i.val < 3 := lt_of_lt_of_le i.isLt ht
    interval_cases hi_v : i.val <;> fin_cases j <;> simp [f, ce3Vec, hi_v] at hij ⊢
  · intro i
    have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by
      have := lt_of_lt_of_le i.isLt ht; omega
    rcases hi with h | h | h
    · have h1 : (⟨i.val, by omega⟩ : Fin 4) = 0 := Fin.ext h
      have h2 : (⟨i.val, lt_of_lt_of_le i.isLt ht⟩ : Fin 3) = 0 := Fin.ext h
      simp [f, h1, h2, ce3Vec]
    · have h1 : (⟨i.val, by omega⟩ : Fin 4) = 1 := Fin.ext h
      have h2 : (⟨i.val, lt_of_lt_of_le i.isLt ht⟩ : Fin 3) = 1 := Fin.ext h
      simp [f, h1, h2, ce3Vec]
    · have h1 : (⟨i.val, by omega⟩ : Fin 4) = 2 := Fin.ext h
      have h2 : (⟨i.val, lt_of_lt_of_le i.isLt ht⟩ : Fin 3) = 2 := Fin.ext h
      simp [f, h1, h2, ce3Vec]

private lemma ce3_span_prefixFinset (i : Fin 3) :
    Submodule.span ℝ ((prefixFinset (fun j : Fin 3 ↦ ce3Vec j.castSucc) i :
        Finset (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) =
      coordPrefixSubspace 3 i.val := by
  have hset : ((prefixFinset (fun j : Fin 3 ↦ ce3Vec j.castSucc) i :
        Finset (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) =
      Set.range (fun j : Fin (min i.val 4) ↦
        ce3Vec ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right _ _)⟩) := by
    ext x
    simp only [Finset.mem_coe, mem_prefixFinset_iff, Set.mem_range]
    constructor
    · rintro ⟨j, hji, rfl⟩
      exact ⟨⟨j.val, lt_min hji (by omega)⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      have hlt : j.val < i.val := lt_of_lt_of_le j.isLt (min_le_left _ _)
      exact ⟨⟨j.val, lt_trans hlt i.isLt⟩, hlt, rfl⟩
  rw [hset, ← prefixSpan_eq_span]
  exact ce3_prefixSpan_eq i.val (Nat.le_of_lt i.isLt)

private lemma ce3_strict_greedy :
    IsStrictGreedySeq (rangeFinset ce3Vec) (fun j : Fin 3 ↦ ce3Vec j.castSucc) := by
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j ↦ ce3Vec j.castSucc
  have hvinj : Function.Injective v := fun a b h ↦
    Fin.castSucc_injective 3 (ce3Vec_injective h)
  rw [isStrictGreedySeq_iff]
  refine ⟨fun i ↦ mem_rangeFinset_iff.mpr ⟨i.castSucc, rfl⟩, hvinj, fun i p hpP hpnot hpne ↦ ?_⟩
  obtain ⟨r, rfl⟩ := mem_rangeFinset_iff.mp hpP
  have hvi_not : v i ∉ prefixFinset v i := not_mem_prefixFinset hvinj i
  rw [finsetVol_finsetInsert _ hpnot, finsetVol_finsetInsert _ hvi_not]
  have hpref_pos : 0 < finsetVol (prefixFinset v i) := by
    fin_cases i
    · have h0 : prefixFinset v 0 = ∅ := by ext x; simp [mem_prefixFinset_iff]
      rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, h0, finsetVol_empty]
      exact zero_lt_one
    · have h1 : prefixFinset v 1 = {ce3Vec 0} := by
        ext x
        simp only [mem_prefixFinset_iff, Finset.mem_singleton, v]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hj0 : j = 0 := Fin.ext (by have : j.val < 1 := hj; omega)
          subst hj0; rfl
        · rintro rfl; exact ⟨0, by decide, rfl⟩
      rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, h1, finsetVol_singleton]
      have hnorm : ‖ce3Vec 0‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp [ce3Vec, Fin.sum_univ_three]
      linarith
    · have h2 : prefixFinset v 2 = rangeFinset (fun j : Fin 2 ↦ ce3Vec ⟨j.val, by omega⟩) := by
        ext x
        simp only [mem_prefixFinset_iff, mem_rangeFinset_iff, v]
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact ⟨⟨j.val, hj⟩, rfl⟩
        · rintro ⟨j, rfl⟩
          exact ⟨⟨j.val, by omega⟩, j.isLt, rfl⟩
      rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, h2]
      have h2inj : Function.Injective (fun j : Fin 2 ↦ ce3Vec ⟨j.val, by omega⟩) := fun a b h ↦
        Fin.ext (by simpa using congrArg Fin.val (ce3Vec_injective h))
      rw [finsetVol_rangeFinset_of_injective h2inj, InnerProductSpace.parallelepipedVol_def,
        Real.sqrt_pos, Matrix.det_fin_two]
      simp only [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_three, ce3Vec]
      norm_num
  refine mul_lt_mul_of_pos_right ?_ hpref_pos
  rw [ce3_span_prefixFinset i]
  have hsq_lt :
      Metric.infDist (ce3Vec r) (coordPrefixSubspace 3 i.val : Set _) ^ 2 <
        Metric.infDist (v i) (coordPrefixSubspace 3 i.val : Set _) ^ 2 := by
    rw [infDist_coordPrefixSubspace_sq, infDist_coordPrefixSubspace_sq]
    have hr_ge : i.val ≤ r.val := by
      by_contra hlt
      push Not at hlt
      have hr_in : ce3Vec r ∈ prefixFinset v i :=
        mem_prefixFinset_iff.mpr ⟨⟨r.val, lt_trans hlt i.isLt⟩, hlt, rfl⟩
      exact hpnot hr_in
    have hr_ne : r ≠ i.castSucc := fun h ↦ hpne (by subst h; rfl)
    fin_cases i <;> fin_cases r
    all_goals first
      | exact absurd rfl hr_ne
      | (exfalso; dsimp at hr_ge; omega)
      | (simp only [v, Fin.sum_univ_three, Finset.sum_filter, ce3Vec]; norm_num)
  exact (sq_lt_sq₀ Metric.infDist_nonneg Metric.infDist_nonneg).mp hsq_lt

private lemma ce3_vol_greedy :
    finsetVol (rangeFinset (fun j : Fin 3 ↦ ce3Vec j.castSucc)) = 1 / 1000 := by
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j ↦ ce3Vec j.castSucc
  have hvinj : Function.Injective v := fun a b h ↦
    Fin.castSucc_injective 3 (ce3Vec_injective h)
  rw [finsetVol_rangeFinset_of_injective hvinj, InnerProductSpace.parallelepipedVol_def]
  have hdet : (Matrix.gram ℝ v).det = (1 / 1000 : ℝ) ^ 2 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three, v, ce3Vec]
    norm_num
  rw [hdet, Real.sqrt_sq (by norm_num)]

private lemma ce3_vol_swap :
    InnerProductSpace.parallelepipedVol (fun t : Fin 3 ↦ ce3Vec ⟨1 + t.val, by omega⟩) =
      3249 / 1000000 := by
  rw [InnerProductSpace.parallelepipedVol_def]
  have hdet : (Matrix.gram ℝ (fun t : Fin 3 ↦ ce3Vec ⟨1 + t.val, by omega⟩)).det =
      (3249 / 1000000 : ℝ) ^ 2 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three, ce3Vec]
    norm_num
  rw [hdet, Real.sqrt_sq (by norm_num)]

private lemma one_add_sqrt_three_lt : (1 + Real.sqrt 3 : ℝ) < 3249 / 1000 := by
  have hsqrt : Real.sqrt 3 < 2249 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- **Disproof of Claim 8 (, `main.tex:398-403`)**:
at `k = 3`, `d = 3`, `i = 0` (1-based `i = 1`), the 4-point set `ce3Vec` in `ℝ³` satisfies all
hypotheses of Claim 8 (`v₄' = 0`, strict unique greedy sequence `(v₁, v₂, v₃)` of positive volume),
yet `vol(w₂, w₃, w₄) > (1 + √3) · ∏_{j=1}^3 ‖vⱼ'‖`. -/
theorem refute_zero_claim :
    ∃ (k d : ℕ) (_hk : 2 ≤ k) (_hkd : k ≤ d)
      (P : Finset (EuclideanSpace ℝ (Fin d)))
      (v : Fin (k + 1) → EuclideanSpace ℝ (Fin d))
      (i : Fin k),
      i.val + 1 < k ∧
      P.card = k + 1 ∧
      IsStrictGreedySeq P (fun j : Fin k ↦ v j.castSucc) ∧
      v (Fin.last k) ∈ P ∧
      v (Fin.last k) ∉ rangeFinset (fun j : Fin k ↦ v j.castSucc) ∧
      0 < finsetVol (rangeFinset (fun j : Fin k ↦ v j.castSucc)) ∧
      gramSchmidtVec v (Fin.last k) = 0 ∧
      (1 + Real.sqrt k) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j),
            ‖gramSchmidtVec v j.castSucc‖) <
        InnerProductSpace.parallelepipedVol
          (fun t : Fin (k - i.val) ↦ afterPrefixResidual v i ⟨i.val + 1 + t.val, by omega⟩) := by
  refine ⟨3, 3, by omega, le_rfl, rangeFinset ce3Vec, ce3Vec, 0, by decide,
    card_rangeFinset_of_injective ce3Vec_injective, ce3_strict_greedy,
    mem_rangeFinset_iff.mpr ⟨Fin.last 3, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨j, hj⟩ := mem_rangeFinset_iff.mp h
    have hEq := ce3Vec_injective hj
    have : j.val = 3 := congrArg Fin.val hEq
    omega
  · rw [ce3_vol_greedy]; norm_num
  · -- Show `gramSchmidtVec ce3Vec 3 = 0`.
    rw [gramSchmidtVec_eq_sub_starProjection]
    have hspan : prefixSpan ce3Vec 3 = coordPrefixSubspace 3 3 := ce3_prefixSpan_eq 3 le_rfl
    have hmem : ce3Vec (Fin.last 3) ∈ prefixSpan ce3Vec 3 := by
      rw [hspan, mem_coordPrefixSubspace_iff]
      intro j hj; omega
    have hfix : (prefixSpan ce3Vec 3).starProjection (ce3Vec (Fin.last 3)) = ce3Vec (Fin.last 3) :=
      Submodule.starProjection_eq_self_iff.mpr hmem
    change ce3Vec (Fin.last 3) - (prefixSpan ce3Vec 3).starProjection (ce3Vec (Fin.last 3)) = 0
    rw [hfix, sub_self]
  · -- Compute `∏ ‖vⱼ'‖ = 1/1000` and `vol(w₂, w₃, w₄) = 3249/1000000`.
    have hgs_norm : ∀ j : Fin 3, ‖gramSchmidtVec ce3Vec j.castSucc‖ =
        if j = 0 then 1 else if j = 1 then 1 / 10 else 1 / 100 := by
      intro j
      have hsq : ‖gramSchmidtVec ce3Vec j.castSucc‖ ^ 2 =
          ∑ r ∈ Finset.univ.filter (fun r : Fin 3 ↦ j.val ≤ r.val), (ce3Vec j.castSucc r) ^ 2 := by
        rw [gramSchmidtVec_eq_sub_starProjection, ← infDist_submodule_eq_norm_sub_starProjection]
        have hsp : prefixSpan ce3Vec j.castSucc.val = coordPrefixSubspace 3 j.val :=
          ce3_prefixSpan_eq j.val (Nat.le_of_lt j.isLt)
        rw [hsp]
        exact infDist_coordPrefixSubspace_sq 3 j.val (ce3Vec j.castSucc)
      fin_cases j
      · dsimp only
        have h1 : ‖gramSchmidtVec ce3Vec (0 : Fin 3).castSucc‖ ^ 2 = (1 : ℝ) ^ 2 := by
          rw [show (0 : Fin 3) = ⟨0, by decide⟩ from rfl, hsq]
          simp [Fin.sum_univ_three, ce3Vec]
        have h2 := congrArg Real.sqrt h1
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at h2
        simpa using h2
      · dsimp only
        have h1 : ‖gramSchmidtVec ce3Vec (1 : Fin 3).castSucc‖ ^ 2 = (1 / 10 : ℝ) ^ 2 := by
          rw [show (1 : Fin 3) = ⟨1, by decide⟩ from rfl, hsq]
          simp [Fin.sum_univ_three, Finset.sum_filter, ce3Vec]
        have h2 := congrArg Real.sqrt h1
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at h2
        simpa using h2
      · dsimp only
        have h1 : ‖gramSchmidtVec ce3Vec (2 : Fin 3).castSucc‖ ^ 2 = (1 / 100 : ℝ) ^ 2 := by
          rw [show (2 : Fin 3) = ⟨2, by decide⟩ from rfl, hsq]
          simp [Fin.sum_univ_three, Finset.sum_filter, ce3Vec]
        have h2 := congrArg Real.sqrt h1
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at h2
        simpa using h2
    have hprod : (∏ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (0 : Fin 3) ≤ j),
        ‖gramSchmidtVec ce3Vec j.castSucc‖) = 1 / 1000 := by
      have hall : Finset.univ.filter (fun j : Fin 3 ↦ (0 : Fin 3) ≤ j) = Finset.univ := by
        ext j; simp
      rw [hall, Fin.prod_univ_three, hgs_norm 0, hgs_norm 1, hgs_norm 2]
      norm_num
    have hres_vol : InnerProductSpace.parallelepipedVol
        (fun t : Fin (3 - (0 : Fin 3).val) ↦
          afterPrefixResidual ce3Vec 0 ⟨(0 : Fin 3).val + 1 + t.val, by omega⟩) =
        3249 / 1000000 := by
      have hfun : (fun t : Fin 3 ↦ afterPrefixResidual ce3Vec 0 ⟨0 + 1 + t.val, by omega⟩) =
          (fun t : Fin 3 ↦ ce3Vec ⟨1 + t.val, by omega⟩) := by
        funext t
        rw [afterPrefixResidual_zero]
      exact (congrArg InnerProductSpace.parallelepipedVol hfun).trans ce3_vol_swap
    rw [hprod, hres_vol]
    have hlt := one_add_sqrt_three_lt
    push_cast
    linarith

/-- **Disproof of Theorem 5 (, Local Optimality, `main.tex:253-258`)**:
there exist `k = 3`, `d = 3` (`1 ≤ k ≤ d`), and a 4-point set `P ⊆ ℝ³` with `0 < maxDet 3 P`
such that for **every** greedy output `V` on `P`, `0 < finsetVol V` and `V` is NOT
`(1 + √k)`-locally optimal (there exist `v ∈ V` and `w ∈ P \ V` with
`(1 + √k) * finsetVol V < finsetVol (swapFinset V v w)`). -/
theorem refute_local_optimality_theorem :
    ∃ (k d : ℕ) (_hk : 1 ≤ k) (_hkd : k ≤ d)
      (P : Finset (EuclideanSpace ℝ (Fin d))),
      k + 1 ≤ P.card ∧
      0 < maxDet k P ∧
      ∀ V : Finset (EuclideanSpace ℝ (Fin d)), IsGreedyOutput P V k →
        0 < finsetVol V ∧
        ¬ IsLocallyOptimal P V k (Real.sqrt k) ∧
        ∃ v ∈ V, ∃ w ∈ P, w ∉ V ∧
          (1 + Real.sqrt k) * finsetVol V < finsetVol (swapFinset V v w) := by
  let v3 : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j ↦ ce3Vec j.castSucc
  have hP_card : (rangeFinset ce3Vec).card = 4 := card_rangeFinset_of_injective ce3Vec_injective
  have hv3_sub : rangeFinset v3 ⊆ rangeFinset ce3Vec := by
    intro x hx
    obtain ⟨j, rfl⟩ := mem_rangeFinset_iff.mp hx
    exact mem_rangeFinset_iff.mpr ⟨j.castSucc, rfl⟩
  have hv3_inj : Function.Injective v3 := fun a b h ↦
    Fin.castSucc_injective 3 (ce3Vec_injective h)
  have hv3_card : (rangeFinset v3).card = 3 := card_rangeFinset_of_injective hv3_inj
  have hmaxDet_pos : 0 < maxDet 3 (rangeFinset ce3Vec) := by
    have hle := finsetDet_le_maxDet hv3_sub hv3_card
    rw [finsetDet_eq_sq, ce3_vol_greedy] at hle
    linarith
  refine ⟨3, 3, by omega, le_rfl, rangeFinset ce3Vec, by omega, hmaxDet_pos, fun V hV ↦ ?_⟩
  have hV_eq : V = rangeFinset v3 := ce3_strict_greedy.eq_rangeFinset_of_isGreedyOutput hV
  subst hV_eq
  have hvol_pos : 0 < finsetVol (rangeFinset v3) := by rw [ce3_vol_greedy]; norm_num
  have hswap_eq : swapFinset (rangeFinset v3) (ce3Vec 0) (ce3Vec 3) =
      rangeFinset (fun t : Fin 3 ↦ ce3Vec ⟨1 + t.val, by omega⟩) := by
    ext x
    simp only [mem_swapFinset_iff, mem_rangeFinset_iff, v3]
    constructor
    · rintro (rfl | ⟨hne, ⟨j, rfl⟩⟩)
      · exact ⟨2, rfl⟩
      · fin_cases j
        · exact absurd rfl hne
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    · rintro ⟨t, rfl⟩
      fin_cases t
      · exact Or.inr ⟨fun h ↦ by
          have := congrArg Fin.val (ce3Vec_injective h); norm_num at this, ⟨1, rfl⟩⟩
      · exact Or.inr ⟨fun h ↦ by
          have := congrArg Fin.val (ce3Vec_injective h); norm_num at this, ⟨2, rfl⟩⟩
      · exact Or.inl rfl
  have hswap_inj : Function.Injective (fun t : Fin 3 ↦ ce3Vec ⟨1 + t.val, by omega⟩) := by
    intro a b h
    have hval := congrArg Fin.val (ce3Vec_injective h)
    dsimp only at hval
    exact Fin.ext (by omega)
  have hswap_vol : finsetVol (swapFinset (rangeFinset v3) (ce3Vec 0) (ce3Vec 3)) =
      3249 / 1000000 := by
    rw [hswap_eq, finsetVol_rangeFinset_of_injective hswap_inj, ce3_vol_swap]
  have h0_mem : ce3Vec 0 ∈ rangeFinset v3 := mem_rangeFinset_iff.mpr ⟨0, rfl⟩
  have h3_mem : ce3Vec 3 ∈ rangeFinset ce3Vec := mem_rangeFinset_iff.mpr ⟨3, rfl⟩
  have h3_not : ce3Vec 3 ∉ rangeFinset v3 := by
    intro h
    obtain ⟨j, hj⟩ := mem_rangeFinset_iff.mp h
    have : j.val = 3 := congrArg Fin.val (ce3Vec_injective hj)
    omega
  have hstrict : (1 + Real.sqrt (3 : ℕ)) * finsetVol (rangeFinset v3) <
      finsetVol (swapFinset (rangeFinset v3) (ce3Vec 0) (ce3Vec 3)) := by
    rw [ce3_vol_greedy, hswap_vol]
    have hlt := one_add_sqrt_three_lt
    push_cast
    linarith
  refine ⟨hvol_pos, ?_, ce3Vec 0, h0_mem, ce3Vec 3, h3_mem, h3_not, hstrict⟩
  intro hloc
  exact not_lt_of_ge (hloc.swap_le h0_mem h3_mem h3_not) hstrict

end ZeroClaimAndLocalOptimality

/-! ### Counterexample for Claim 7 -/

section NonzeroClaim

private noncomputable def ce4Vec : Fin 4 → EuclideanSpace ℝ (Fin 4)
  | 0 => WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]
  | 1 => WithLp.toLp 2 ![-(9 / 10 : ℝ), 1 / 10, 0, 0]
  | 2 => WithLp.toLp 2 ![-(9 / 10 : ℝ), -(9 / 100), 1 / 100, 0]
  | 3 => WithLp.toLp 2 ![(9 / 10 : ℝ), 9 / 100, 9 / 1000, 1 / 10000]

private lemma ce4Vec_injective : Function.Injective ce4Vec := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) hij
    simp [ce4Vec] at h; norm_num at h
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) hij
    simp [ce4Vec] at h; norm_num at h
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) hij
    simp [ce4Vec] at h; norm_num at h
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) hij
    simp [ce4Vec] at h; norm_num at h
  · rfl
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1) hij
    simp [ce4Vec] at h; norm_num at h
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) hij
    simp [ce4Vec] at h; norm_num at h
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) hij
    simp [ce4Vec] at h; norm_num at h
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1) hij
    simp [ce4Vec] at h; norm_num at h
  · rfl
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) hij
    simp [ce4Vec] at h; norm_num at h
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) hij
    simp [ce4Vec] at h; norm_num at h
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) hij
    simp [ce4Vec] at h; norm_num at h
  · exfalso; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) hij
    simp [ce4Vec] at h; norm_num at h
  · rfl

private lemma ce4_prefixSpan_eq (t : ℕ) (ht : t ≤ 3) :
    prefixSpan ce4Vec t = coordPrefixSubspace 4 t := by
  rw [prefixSpan_eq_span]
  let f : Fin t → EuclideanSpace ℝ (Fin 4) := fun j ↦ ce4Vec ⟨j.val, by omega⟩
  have hrange :
      Set.range (fun j : Fin (min t 4) ↦ ce4Vec ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right _ _)⟩) =
        Set.range f := by
    ext x
    simp only [Set.mem_range, f]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨⟨j.val, by omega⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨⟨j.val, by omega⟩, rfl⟩
  rw [hrange]
  apply span_eq_coordPrefixSubspace_of_lowerTriangular (by omega) f
  · intro i j hij
    have hi : i.val < 3 := lt_of_lt_of_le i.isLt ht
    interval_cases hi_v : i.val <;> fin_cases j <;> simp [f, ce4Vec, hi_v] at hij ⊢
  · intro i
    have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by
      have := lt_of_lt_of_le i.isLt ht; omega
    rcases hi with h | h | h
    · have h1 : (⟨i.val, by omega⟩ : Fin 4) = 0 := Fin.ext h
      simp [f, h1, ce4Vec]
    · have h1 : (⟨i.val, by omega⟩ : Fin 4) = 1 := Fin.ext h
      simp [f, h1, ce4Vec]
    · have h1 : (⟨i.val, by omega⟩ : Fin 4) = 2 := Fin.ext h
      simp [f, h1, ce4Vec]

private lemma ce4_span_prefixFinset (i : Fin 3) :
    Submodule.span ℝ ((prefixFinset (fun j : Fin 3 ↦ ce4Vec j.castSucc) i :
        Finset (EuclideanSpace ℝ (Fin 4))) : Set (EuclideanSpace ℝ (Fin 4))) =
      coordPrefixSubspace 4 i.val := by
  have hset : ((prefixFinset (fun j : Fin 3 ↦ ce4Vec j.castSucc) i :
        Finset (EuclideanSpace ℝ (Fin 4))) : Set (EuclideanSpace ℝ (Fin 4))) =
      Set.range (fun j : Fin (min i.val 4) ↦
        ce4Vec ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right _ _)⟩) := by
    ext x
    simp only [Finset.mem_coe, mem_prefixFinset_iff, Set.mem_range]
    constructor
    · rintro ⟨j, hji, rfl⟩
      exact ⟨⟨j.val, lt_min hji (by omega)⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      have hlt : j.val < i.val := lt_of_lt_of_le j.isLt (min_le_left _ _)
      exact ⟨⟨j.val, lt_trans hlt i.isLt⟩, hlt, rfl⟩
  rw [hset, ← prefixSpan_eq_span]
  exact ce4_prefixSpan_eq i.val (Nat.le_of_lt i.isLt)

private lemma ce4_strict_greedy :
    IsStrictGreedySeq (rangeFinset ce4Vec) (fun j : Fin 3 ↦ ce4Vec j.castSucc) := by
  let v : Fin 3 → EuclideanSpace ℝ (Fin 4) := fun j ↦ ce4Vec j.castSucc
  have hvinj : Function.Injective v := fun a b h ↦
    Fin.castSucc_injective 3 (ce4Vec_injective h)
  rw [isStrictGreedySeq_iff]
  refine ⟨fun i ↦ mem_rangeFinset_iff.mpr ⟨i.castSucc, rfl⟩, hvinj, fun i p hpP hpnot hpne ↦ ?_⟩
  obtain ⟨r, rfl⟩ := mem_rangeFinset_iff.mp hpP
  have hvi_not : v i ∉ prefixFinset v i := not_mem_prefixFinset hvinj i
  rw [finsetVol_finsetInsert _ hpnot, finsetVol_finsetInsert _ hvi_not]
  have hpref_pos : 0 < finsetVol (prefixFinset v i) := by
    fin_cases i
    · have h0 : prefixFinset v 0 = ∅ := by ext x; simp [mem_prefixFinset_iff]
      rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, h0, finsetVol_empty]
      exact zero_lt_one
    · have h1 : prefixFinset v 1 = {ce4Vec 0} := by
        ext x
        simp only [mem_prefixFinset_iff, Finset.mem_singleton, v]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hj0 : j = 0 := Fin.ext (by have : j.val < 1 := hj; omega)
          subst hj0; rfl
        · rintro rfl; exact ⟨0, by decide, rfl⟩
      rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, h1, finsetVol_singleton]
      have hnorm : ‖ce4Vec 0‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp [ce4Vec, Fin.sum_univ_four]
      linarith
    · have h2 : prefixFinset v 2 = rangeFinset (fun j : Fin 2 ↦ ce4Vec ⟨j.val, by omega⟩) := by
        ext x
        simp only [mem_prefixFinset_iff, mem_rangeFinset_iff, v]
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact ⟨⟨j.val, hj⟩, rfl⟩
        · rintro ⟨j, rfl⟩
          exact ⟨⟨j.val, by omega⟩, j.isLt, rfl⟩
      rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, h2]
      have h2inj : Function.Injective (fun j : Fin 2 ↦ ce4Vec ⟨j.val, by omega⟩) := fun a b h ↦
        Fin.ext (by simpa using congrArg Fin.val (ce4Vec_injective h))
      rw [finsetVol_rangeFinset_of_injective h2inj, InnerProductSpace.parallelepipedVol_def,
        Real.sqrt_pos, Matrix.det_fin_two]
      simp only [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_four, ce4Vec]
      norm_num
  refine mul_lt_mul_of_pos_right ?_ hpref_pos
  rw [ce4_span_prefixFinset i]
  have hsq_lt :
      Metric.infDist (ce4Vec r) (coordPrefixSubspace 4 i.val : Set _) ^ 2 <
        Metric.infDist (v i) (coordPrefixSubspace 4 i.val : Set _) ^ 2 := by
    rw [infDist_coordPrefixSubspace_sq, infDist_coordPrefixSubspace_sq]
    have hr_ge : i.val ≤ r.val := by
      by_contra hlt
      push Not at hlt
      have hr_in : ce4Vec r ∈ prefixFinset v i :=
        mem_prefixFinset_iff.mpr ⟨⟨r.val, lt_trans hlt i.isLt⟩, hlt, rfl⟩
      exact hpnot hr_in
    have hr_ne : r ≠ i.castSucc := fun h ↦ hpne (by subst h; rfl)
    fin_cases i <;> fin_cases r
    all_goals first
      | exact absurd rfl hr_ne
      | (exfalso; dsimp at hr_ge; omega)
      | (simp only [v, Fin.sum_univ_four, Finset.sum_filter, ce4Vec]; norm_num)
  exact (sq_lt_sq₀ Metric.infDist_nonneg Metric.infDist_nonneg).mp hsq_lt

/-- **Disproof of Claim 7 (, `main.tex:303-308`)**:
at `k = 3`, `d = 4`, `i = 0` (1-based `i = 1`), the 4-point set `ce4Vec` in `ℝ⁴` satisfies all
hypotheses of Claim 7 (`v₄' ≠ 0`, strict unique greedy sequence `(v₁, v₂, v₃)` of positive volume),
yet `vol(w₂, w₃, w₄) > √(3 + 1) · ∏_{j=1}^3 ‖vⱼ'‖` (in fact `> (1 + √3) · ∏_{j=1}^3 ‖vⱼ'‖`). -/
theorem refute_nonzero_claim :
    ∃ (k d : ℕ) (_hk : 2 ≤ k) (_hkd : k ≤ d)
      (P : Finset (EuclideanSpace ℝ (Fin d)))
      (v : Fin (k + 1) → EuclideanSpace ℝ (Fin d))
      (i : Fin k),
      i.val + 1 < k ∧
      P.card = k + 1 ∧
      IsStrictGreedySeq P (fun j : Fin k ↦ v j.castSucc) ∧
      v (Fin.last k) ∈ P ∧
      v (Fin.last k) ∉ rangeFinset (fun j : Fin k ↦ v j.castSucc) ∧
      0 < finsetVol (rangeFinset (fun j : Fin k ↦ v j.castSucc)) ∧
      gramSchmidtVec v (Fin.last k) ≠ 0 ∧
      Real.sqrt (k + 1) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ≤ j),
            ‖gramSchmidtVec v j.castSucc‖) <
        InnerProductSpace.parallelepipedVol
          (fun t : Fin (k - i.val) ↦ afterPrefixResidual v i ⟨i.val + 1 + t.val, by omega⟩) := by
  let v3 : Fin 3 → EuclideanSpace ℝ (Fin 4) := fun j ↦ ce4Vec j.castSucc
  have hv3_inj : Function.Injective v3 := fun a b h ↦
    Fin.castSucc_injective 3 (ce4Vec_injective h)
  have hvol_v3 : finsetVol (rangeFinset v3) = 1 / 1000 := by
    rw [finsetVol_rangeFinset_of_injective hv3_inj, InnerProductSpace.parallelepipedVol_def]
    have hdet : (Matrix.gram ℝ v3).det = (1 / 1000 : ℝ) ^ 2 := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_four, v3, ce4Vec]
      norm_num
    rw [hdet, Real.sqrt_sq (by norm_num)]
  refine ⟨3, 4, by omega, by omega, rangeFinset ce4Vec, ce4Vec, 0, by decide,
    card_rangeFinset_of_injective ce4Vec_injective, ce4_strict_greedy,
    mem_rangeFinset_iff.mpr ⟨Fin.last 3, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨j, hj⟩ := mem_rangeFinset_iff.mp h
    have : j.val = 3 := congrArg Fin.val (ce4Vec_injective hj)
    omega
  · rw [hvol_v3]; norm_num
  · -- Show `gramSchmidtVec ce4Vec 3 ≠ 0` by evaluating coordinate 3 (= 1/10000).
    intro hzero
    rw [gramSchmidtVec_eq_sub_starProjection] at hzero
    have hsp : prefixSpan ce4Vec 3 = coordPrefixSubspace 4 3 := ce4_prefixSpan_eq 3 le_rfl
    have hproj_mem :
        (prefixSpan ce4Vec 3).starProjection (ce4Vec (Fin.last 3)) ∈ coordPrefixSubspace 4 3 :=
      hsp ▸ (prefixSpan ce4Vec 3).starProjection_apply_mem (ce4Vec (Fin.last 3))
    have hproj3 : ((prefixSpan ce4Vec 3).starProjection (ce4Vec (Fin.last 3))) 3 = 0 :=
      (mem_coordPrefixSubspace_iff.mp hproj_mem) 3 (by decide)
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 3) hzero
    change (ce4Vec (Fin.last 3)) 3 -
      ((prefixSpan ce4Vec 3).starProjection (ce4Vec (Fin.last 3))) 3 = 0 at hcoord
    rw [hproj3, sub_zero] at hcoord
    simp [ce4Vec] at hcoord
  · -- Compute `∏ ‖vⱼ'‖ = 1/1000` and compare squares.
    have hgs_norm : ∀ j : Fin 3, ‖gramSchmidtVec ce4Vec j.castSucc‖ =
        if j = 0 then 1 else if j = 1 then 1 / 10 else 1 / 100 := by
      intro j
      have hsq : ‖gramSchmidtVec ce4Vec j.castSucc‖ ^ 2 =
          ∑ r ∈ Finset.univ.filter (fun r : Fin 4 ↦ j.val ≤ r.val), (ce4Vec j.castSucc r) ^ 2 := by
        rw [gramSchmidtVec_eq_sub_starProjection, ← infDist_submodule_eq_norm_sub_starProjection]
        have hsp : prefixSpan ce4Vec j.castSucc.val = coordPrefixSubspace 4 j.val :=
          ce4_prefixSpan_eq j.val (Nat.le_of_lt j.isLt)
        rw [hsp]
        exact infDist_coordPrefixSubspace_sq 4 j.val (ce4Vec j.castSucc)
      fin_cases j
      · dsimp only
        have h1 : ‖gramSchmidtVec ce4Vec (0 : Fin 3).castSucc‖ ^ 2 = (1 : ℝ) ^ 2 := by
          rw [show (0 : Fin 3) = ⟨0, by decide⟩ from rfl, hsq]
          simp [Fin.sum_univ_four, ce4Vec]
        have h2 := congrArg Real.sqrt h1
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at h2
        simpa using h2
      · dsimp only
        have h1 : ‖gramSchmidtVec ce4Vec (1 : Fin 3).castSucc‖ ^ 2 = (1 / 10 : ℝ) ^ 2 := by
          rw [show (1 : Fin 3) = ⟨1, by decide⟩ from rfl, hsq]
          simp [Fin.sum_univ_four, Finset.sum_filter, ce4Vec]
        have h2 := congrArg Real.sqrt h1
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at h2
        simpa using h2
      · dsimp only
        have h1 : ‖gramSchmidtVec ce4Vec (2 : Fin 3).castSucc‖ ^ 2 = (1 / 100 : ℝ) ^ 2 := by
          rw [show (2 : Fin 3) = ⟨2, by decide⟩ from rfl, hsq]
          simp [Fin.sum_univ_four, Finset.sum_filter, ce4Vec]
        have h2 := congrArg Real.sqrt h1
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at h2
        simpa using h2
    have hprod : (∏ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (0 : Fin 3) ≤ j),
        ‖gramSchmidtVec ce4Vec j.castSucc‖) = 1 / 1000 := by
      have hall : Finset.univ.filter (fun j : Fin 3 ↦ (0 : Fin 3) ≤ j) = Finset.univ := by
        ext j; simp
      rw [hall, Fin.prod_univ_three, hgs_norm 0, hgs_norm 1, hgs_norm 2]
      norm_num
    have hfun : (fun t : Fin (3 - (0 : Fin 3).val) ↦
          afterPrefixResidual ce4Vec 0 ⟨(0 : Fin 3).val + 1 + t.val, by omega⟩) =
        (fun t : Fin 3 ↦ ce4Vec ⟨1 + t.val, by omega⟩) := by
      funext t
      rw [afterPrefixResidual_zero]
      exact congrArg ce4Vec (Fin.ext (by simp))
    rw [hprod, hfun]
    have hdet_gt : (2 / 1000 : ℝ) ^ 2 <
        (Matrix.gram ℝ (fun t : Fin 3 ↦ ce4Vec ⟨1 + t.val, by omega⟩)).det := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_four, ce4Vec]
      norm_num
    have hsqrt4 : Real.sqrt ((3 : ℕ) + 1 : ℝ) = 2 := by
      rw [show ((3 : ℕ) + 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4]
    have hvol_sq := InnerProductSpace.parallelepipedVol_sq
      (fun t : Fin 3 ↦ ce4Vec ⟨1 + t.val, by omega⟩)
    rw [← hvol_sq] at hdet_gt
    have hlt := (sq_lt_sq₀ (by norm_num) (InnerProductSpace.parallelepipedVol_nonneg _)).mp hdet_gt
    linarith

end NonzeroClaim

/-! ### Counterexample for Theorem 10 (Offline Greedy Approximation Factor, `main.tex:501-506`) -/

section OfflineGreedyRefutation

private noncomputable def had8Basis (j : Fin 8) : EuclideanSpace ℝ (Fin 8) :=
  ((1 / 100 : ℝ) ^ j.val) • EuclideanSpace.single j (1 : ℝ)

private noncomputable def had8Row (r : Fin 8) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 (fun j : Fin 8 ↦
    (99 / 100 : ℝ) * Matrix.sylvesterHadamard 3 r j * (1 / 100 : ℝ) ^ j.val)

private lemma sylvesterHadamard_entry_sq (m : ℕ) (r j : Fin (2 ^ m)) :
    (Matrix.sylvesterHadamard m r j) ^ 2 = 1 := by
  let ρ := (Matrix.bitsEquiv m).symm r
  let σ := (Matrix.bitsEquiv m).symm j
  have hr : Matrix.bitsEquiv m ρ = r := (Matrix.bitsEquiv m).apply_symm_apply r
  have hj : Matrix.bitsEquiv m σ = j := (Matrix.bitsEquiv m).apply_symm_apply j
  rw [← hr, ← hj, Matrix.sylvesterHadamard_bitsEquiv_apply]
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma had8Basis_coord (j t : Fin 8) :
    had8Basis j t = if t = j then (1 / 100 : ℝ) ^ j.val else 0 := by
  simp [had8Basis, EuclideanSpace.single]

private lemma had8Basis_injective : Function.Injective had8Basis := by
  intro a b hab
  by_contra hne
  have h := congrArg (fun x : EuclideanSpace ℝ (Fin 8) ↦ x a) hab
  rw [had8Basis_coord, had8Basis_coord] at h
  simp only [↓reduceIte, hne] at h
  exact (pow_ne_zero a.val (by norm_num : (1 / 100 : ℝ) ≠ 0)) h

private lemma had8Row_injective : Function.Injective had8Row := by
  intro a b hab
  have hcol : (Matrix.sylvesterHadamard 3).col a = (Matrix.sylvesterHadamard 3).col b := by
    funext j
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 8) ↦ x j) hab
    simp only [had8Row, PiLp.toLp_apply] at h
    have hnz : (99 / 100 : ℝ) * (1 / 100 : ℝ) ^ j.val ≠ 0 := by positivity
    have hmul : Matrix.sylvesterHadamard 3 a j * ((99 / 100 : ℝ) * (1 / 100 : ℝ) ^ j.val) =
        Matrix.sylvesterHadamard 3 b j * ((99 / 100 : ℝ) * (1 / 100 : ℝ) ^ j.val) := by
      linarith
    have heq := mul_right_cancel₀ hnz hmul
    change (Matrix.sylvesterHadamard 3)ᵀ a j = (Matrix.sylvesterHadamard 3)ᵀ b j
    rw [Matrix.sylvesterHadamard_transpose 3]
    exact heq
  exact Matrix.sylvesterHadamard_col_injective 3 hcol

private lemma had8Basis_ne_had8Row (j r : Fin 8) : had8Basis j ≠ had8Row r := by
  intro hEq
  let t : Fin 8 := if j = 0 then 1 else 0
  have htj : t ≠ j := by
    by_cases hj : j = 0
    · simp [t, hj]
    · simp [t, hj, Ne.symm]
  have h := congrArg (fun x : EuclideanSpace ℝ (Fin 8) ↦ x t) hEq
  rw [had8Basis_coord] at h
  simp only [htj, ↓reduceIte, had8Row, PiLp.toLp_apply] at h
  have hsq := congrArg (· ^ 2) h
  have hHsq : (Matrix.sylvesterHadamard 3 r t) ^ 2 = 1 := sylvesterHadamard_entry_sq 3 r t
  have hpos : (0 : ℝ) < ((99 / 100 : ℝ) * Matrix.sylvesterHadamard 3 r t *
      (1 / 100 : ℝ) ^ t.val) ^ 2 := by
    calc ((99 / 100 : ℝ) * Matrix.sylvesterHadamard 3 r t * (1 / 100 : ℝ) ^ t.val) ^ 2
        = (99 / 100 : ℝ) ^ 2 * (Matrix.sylvesterHadamard 3 r t) ^ 2 *
            ((1 / 100 : ℝ) ^ t.val) ^ 2 := by ring
      _ = (99 / 100 : ℝ) ^ 2 * 1 * ((1 / 100 : ℝ) ^ t.val) ^ 2 := by rw [hHsq]
      _ > 0 := by positivity
  linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]

private lemma had8_prod_bound :
    ∏ i ∈ Finset.Icc (2 : ℕ) 8, (1 + Real.sqrt i) < (99 / 100 : ℝ) ^ 8 * 4096 := by
  have h2 : 1 + Real.sqrt 2 < 5 / 2 := by
    have : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have h3 : 1 + Real.sqrt 3 < 11 / 4 := by
    have : Real.sqrt 3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have h4 : 1 + Real.sqrt 4 = 3 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have h5 : 1 + Real.sqrt 5 < 13 / 4 := by
    have : Real.sqrt 5 < 9 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have h6 : 1 + Real.sqrt 6 < 7 / 2 := by
    have : Real.sqrt 6 < 5 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have h7 : 1 + Real.sqrt 7 < 11 / 3 := by
    have : Real.sqrt 7 < 8 / 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have h8 : 1 + Real.sqrt 8 < 39 / 10 := by
    have : Real.sqrt 8 < 29 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hIcc : Finset.Icc (2 : ℕ) 8 = {2, 3, 4, 5, 6, 7, 8} := by decide
  rw [hIcc]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  push_cast
  have hp2 : 0 < 1 + Real.sqrt 2 := by positivity
  have hp3 : 0 < 1 + Real.sqrt 3 := by positivity
  have hp5 : 0 < 1 + Real.sqrt 5 := by positivity
  have hp6 : 0 < 1 + Real.sqrt 6 := by positivity
  have hp7 : 0 < 1 + Real.sqrt 7 := by positivity
  have hp8 : 0 < 1 + Real.sqrt 8 := by positivity
  have hprod_lt :
      (1 + Real.sqrt 2) * ((1 + Real.sqrt 3) * ((1 + Real.sqrt 4) * ((1 + Real.sqrt 5) *
        ((1 + Real.sqrt 6) * ((1 + Real.sqrt 7) * (1 + Real.sqrt 8)))))) <
      (5 / 2) * ((11 / 4) * (3 * ((13 / 4) * ((7 / 2) * ((11 / 3) * (39 / 10)))))) := by
    have h78 : (1 + Real.sqrt 7) * (1 + Real.sqrt 8) < (11 / 3) * (39 / 10) :=
      mul_lt_mul'' h7 h8 hp7.le hp8.le
    have h68 := mul_lt_mul'' h6 h78 hp6.le (mul_nonneg hp7.le hp8.le)
    have h58 := mul_lt_mul'' h5 h68 hp5.le (by positivity)
    have h48 : (1 + Real.sqrt 4) * ((1 + Real.sqrt 5) *
        ((1 + Real.sqrt 6) * ((1 + Real.sqrt 7) * (1 + Real.sqrt 8)))) <
        3 * ((13 / 4) * ((7 / 2) * ((11 / 3) * (39 / 10)))) := by
      rw [h4]; linarith
    have h38 := mul_lt_mul'' h3 h48 hp3.le (by positivity)
    exact mul_lt_mul'' h2 h38 hp2.le (by positivity)
  have hnum : (5 / 2 : ℝ) * ((11 / 4) * (3 * ((13 / 4) * ((7 / 2) * ((11 / 3) * (39 / 10)))))) <
      (99 / 100 : ℝ) ^ 8 * 4096 := by norm_num
  linarith

/-- **Disproof of Theorem 10 (Application to Standard Determinant Maximization,
`main.tex:501-506`)**: at `k = 8`, `d = 8`, there exists a 16-point set `P ⊆ ℝ⁸` with
`0 < maxDet 8 P` such that for **every** greedy output `V` on `P`, `0 < finsetVol V` and
`finsetVol V < maxVol 8 P / ∏ i ∈ Icc 2 8, (1 + √i)`. -/
theorem refute_greedy_offline_approx_theorem :
    ∃ (k d : ℕ) (_hk : 2 ≤ k) (_hkd : k ≤ d)
      (P : Finset (EuclideanSpace ℝ (Fin d))),
      k ≤ P.card ∧
      0 < maxDet k P ∧
      ∀ V : Finset (EuclideanSpace ℝ (Fin d)), IsGreedyOutput P V k →
        0 < finsetVol V ∧
        finsetVol V < maxVol k P / ∏ i ∈ Finset.Icc 2 k, (1 + Real.sqrt i) := by
  classical
  let P : Finset (EuclideanSpace ℝ (Fin 8)) := rangeFinset had8Basis ∪ rangeFinset had8Row
  have hsubB : rangeFinset had8Basis ⊆ P := Finset.subset_union_left
  have hsubR : rangeFinset had8Row ⊆ P := Finset.subset_union_right
  have hcardB : (rangeFinset had8Basis).card = 8 :=
    card_rangeFinset_of_injective had8Basis_injective
  have hcardR : (rangeFinset had8Row).card = 8 :=
    card_rangeFinset_of_injective had8Row_injective
  have hcardP : 8 ≤ P.card := by
    calc 8 = (rangeFinset had8Basis).card := hcardB.symm
      _ ≤ P.card := Finset.card_le_card hsubB
  -- Compute exact volumes of `had8Basis` and `had8Row`.
  let scaleProd : ℝ := ∏ j : Fin 8, (1 / 100 : ℝ) ^ j.val
  have hscale_pos : 0 < scaleProd := Finset.prod_pos fun j _ ↦ by positivity
  have hgram_det_rows : ∀ (a : Fin 8 → EuclideanSpace ℝ (Fin 8)),
      InnerProductSpace.parallelepipedVol a =
        |(Matrix.of (fun i j : Fin 8 ↦ a i j)).det| := by
    intro a
    let M : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of (fun i j ↦ a i j)
    have hgram : Matrix.gram ℝ a = M * Mᵀ := by
      ext i j
      simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [InnerProductSpace.parallelepipedVol_def, hgram, Matrix.det_mul, Matrix.det_transpose,
      ← sq, Real.sqrt_sq_eq_abs]
  have hvolB : finsetVol (rangeFinset had8Basis) = scaleProd := by
    rw [finsetVol_rangeFinset_of_injective had8Basis_injective, hgram_det_rows]
    have hmat : Matrix.of (fun i j : Fin 8 ↦ had8Basis i j) =
        Matrix.diagonal (fun j : Fin 8 ↦ (1 / 100 : ℝ) ^ j.val) := by
      ext i j
      rw [Matrix.of_apply, had8Basis_coord, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [hmat, Matrix.det_diagonal, abs_of_pos hscale_pos]
  have hvolR : finsetVol (rangeFinset had8Row) = (99 / 100 : ℝ) ^ 8 * 4096 * scaleProd := by
    rw [finsetVol_rangeFinset_of_injective had8Row_injective, hgram_det_rows]
    have hmat : Matrix.of (fun r j : Fin 8 ↦ had8Row r j) =
        ((99 / 100 : ℝ) • Matrix.sylvesterHadamard 3) *
          Matrix.diagonal (fun j : Fin 8 ↦ (1 / 100 : ℝ) ^ j.val) := by
      ext r j
      simp [had8Row, Matrix.mul_diagonal, mul_assoc]
    rw [hmat, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_diagonal, abs_mul,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (99 / 100 : ℝ) ^ 8),
      Matrix.abs_det_sylvesterHadamard_eq_two_pow (by omega), abs_of_pos hscale_pos]
    norm_num
  -- Prove `IsStrictGreedySeq P had8Basis`.
  have hstrict : IsStrictGreedySeq P had8Basis := by
    rw [isStrictGreedySeq_iff]
    refine ⟨fun i ↦ hsubB (mem_rangeFinset_iff.mpr ⟨i, rfl⟩), had8Basis_injective,
      fun i p hpP hpnot hpne ↦ ?_⟩
    have hvi_not : had8Basis i ∉ prefixFinset had8Basis i :=
      not_mem_prefixFinset had8Basis_injective i
    rw [finsetVol_finsetInsert _ hpnot, finsetVol_finsetInsert _ hvi_not]
    -- Show `prefixFinset had8Basis i` has positive volume and spans `coordPrefixSubspace 8 i.val`.
    have hspan_pref : Submodule.span ℝ ((prefixFinset had8Basis i : Finset _) :
        Set (EuclideanSpace ℝ (Fin 8))) = coordPrefixSubspace 8 i.val := by
      let f : Fin i.val → EuclideanSpace ℝ (Fin 8) :=
        fun j ↦ had8Basis ⟨j.val, lt_trans j.isLt i.isLt⟩
      have hset : ((prefixFinset had8Basis i : Finset _) : Set (EuclideanSpace ℝ (Fin 8))) =
          Set.range f := by
        ext x
        simp only [Finset.mem_coe, mem_prefixFinset_iff, Set.mem_range, f]
        constructor
        · rintro ⟨j, hji, rfl⟩; exact ⟨⟨j.val, hji⟩, rfl⟩
        · rintro ⟨j, rfl⟩; exact ⟨⟨j.val, lt_trans j.isLt i.isLt⟩, j.isLt, rfl⟩
      rw [hset]
      apply span_eq_coordPrefixSubspace_of_lowerTriangular (Nat.le_of_lt i.isLt) f
      · intro a b hab
        have hne : b ≠ ⟨a.val, lt_trans a.isLt i.isLt⟩ := fun h ↦ by
          have : b.val = a.val := congrArg Fin.val h; omega
        simp [f, had8Basis_coord, hne]
      · intro a
        simp only [f, had8Basis_coord, ↓reduceIte]
        exact pow_ne_zero _ (by norm_num)
    have hpref_pos : 0 < finsetVol (prefixFinset had8Basis i) := by
      rw [finsetVol_pos_iff_linearIndependent]
      have hfull : LinearIndependent ℝ had8Basis := by
        have hpos : 0 < finsetVol (rangeFinset had8Basis) := hvolB.symm ▸ hscale_pos
        rw [finsetVol_rangeFinset_of_injective had8Basis_injective,
          InnerProductSpace.parallelepipedVol_pos_iff_linearIndependent] at hpos
        exact hpos
      have hsub_li := (finsetVol_pos_iff_linearIndependent (rangeFinset had8Basis)).mp
        (hvolB.symm ▸ hscale_pos)
      have hsub_pref : prefixFinset had8Basis i ⊆ rangeFinset had8Basis :=
        prefixFinset_subset (fun j ↦ mem_rangeFinset_iff.mpr ⟨j, rfl⟩) i
      exact hsub_li.comp (fun x : prefixFinset had8Basis i ↦ ⟨x.1, hsub_pref x.2⟩)
        (fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
    refine mul_lt_mul_of_pos_right ?_ hpref_pos
    rw [hspan_pref]
    have hsq_lt :
        Metric.infDist p (coordPrefixSubspace 8 i.val : Set _) ^ 2 <
          Metric.infDist (had8Basis i) (coordPrefixSubspace 8 i.val : Set _) ^ 2 := by
      rw [infDist_coordPrefixSubspace_sq, infDist_coordPrefixSubspace_sq]
      have hrhs : ∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ i.val ≤ j.val),
          (had8Basis i j) ^ 2 = ((1 / 100 : ℝ) ^ i.val) ^ 2 := by
        rw [Finset.sum_eq_single i]
        · rw [had8Basis_coord]; simp
        · intro j _ hji; rw [had8Basis_coord]; simp [hji]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩) hnot
      rw [hrhs]
      rcases Finset.mem_union.mp hpP with hpB | hpR
      · obtain ⟨j, rfl⟩ := mem_rangeFinset_iff.mp hpB
        have hji : i.val < j.val := by
          have hge : i.val ≤ j.val := by
            by_contra hlt; push Not at hlt
            exact hpnot (mem_prefixFinset_iff.mpr ⟨j, hlt, rfl⟩)
          have hne : j ≠ i := fun h ↦ hpne (h ▸ rfl)
          omega
        have hlhs : ∑ t ∈ Finset.univ.filter (fun t : Fin 8 ↦ i.val ≤ t.val),
            (had8Basis j t) ^ 2 = ((1 / 100 : ℝ) ^ j.val) ^ 2 := by
          rw [Finset.sum_eq_single j]
          · rw [had8Basis_coord]; simp
          · intro t _ htj; rw [had8Basis_coord]; simp [htj]
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.le_of_lt hji⟩) hnot
        rw [hlhs]
        have hlt1 : (1 / 100 : ℝ) ^ j.val < (1 / 100 : ℝ) ^ i.val :=
          pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hji
        exact sq_lt_sq' (by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 100) j.val]) hlt1
      · obtain ⟨r, rfl⟩ := mem_rangeFinset_iff.mp hpR
        have hterm : ∀ j : Fin 8, (had8Row r j) ^ 2 =
            (99 / 100 : ℝ) ^ 2 * ((1 / 100 : ℝ) ^ j.val) ^ 2 := by
          intro j
          simp only [had8Row, PiLp.toLp_apply]
          calc ((99 / 100 : ℝ) * Matrix.sylvesterHadamard 3 r j * (1 / 100 : ℝ) ^ j.val) ^ 2
              = (99 / 100 : ℝ) ^ 2 * (Matrix.sylvesterHadamard 3 r j) ^ 2 *
                  ((1 / 100 : ℝ) ^ j.val) ^ 2 := by ring
            _ = (99 / 100 : ℝ) ^ 2 * 1 * ((1 / 100 : ℝ) ^ j.val) ^ 2 := by
                  rw [sylvesterHadamard_entry_sq 3 r j]
            _ = (99 / 100 : ℝ) ^ 2 * ((1 / 100 : ℝ) ^ j.val) ^ 2 := by ring
        have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ i.val ≤ j.val),
            (had8Row r j) ^ 2 ≤
            (99 / 100 : ℝ) ^ 2 * (((1 / 100 : ℝ) ^ i.val) ^ 2 +
              7 * ((1 / 100 : ℝ) ^ (i.val + 1)) ^ 2) := by
          calc ∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ i.val ≤ j.val), (had8Row r j) ^ 2
              = (99 / 100 : ℝ) ^ 2 *
                  ∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ i.val ≤ j.val),
                    ((1 / 100 : ℝ) ^ j.val) ^ 2 := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ ↦ hterm j
            _ ≤ (99 / 100 : ℝ) ^ 2 * (((1 / 100 : ℝ) ^ i.val) ^ 2 +
                  7 * ((1 / 100 : ℝ) ^ (i.val + 1)) ^ 2) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  have hi_mem : i ∈ Finset.univ.filter (fun j : Fin 8 ↦ i.val ≤ j.val) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩
                  rw [← Finset.add_sum_erase _ _ hi_mem]
                  gcongr
                  let tailSet : Finset (Fin 8) :=
                    (Finset.univ.filter (fun j : Fin 8 ↦ i.val ≤ j.val)).erase i
                  have hrest_le : ∀ j ∈ tailSet,
                      ((1 / 100 : ℝ) ^ j.val) ^ 2 ≤ ((1 / 100 : ℝ) ^ (i.val + 1)) ^ 2 := by
                    intro j hj
                    have hne : j ≠ i := Finset.ne_of_mem_erase hj
                    have hge : i.val ≤ j.val :=
                      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
                    have hsucc : i.val + 1 ≤ j.val := by
                      have : j.val ≠ i.val := fun h ↦ hne (Fin.ext h)
                      omega
                    have hpow : (1 / 100 : ℝ) ^ j.val ≤ (1 / 100 : ℝ) ^ (i.val + 1) :=
                      pow_le_pow_of_le_one (by norm_num) (by norm_num) hsucc
                    exact pow_le_pow_left₀ (by positivity) hpow 2
                  have hcard_le : tailSet.card ≤ 7 := by
                    have h1 : (Finset.univ.filter (fun j : Fin 8 ↦ i.val ≤ j.val)).card ≤ 8 :=
                      (Finset.card_filter_le _ _).trans (by simp)
                    dsimp only [tailSet]
                    rw [Finset.card_erase_of_mem hi_mem]
                    omega
                  calc ∑ j ∈ tailSet, ((1 / 100 : ℝ) ^ j.val) ^ 2
                      ≤ ∑ _j ∈ tailSet, ((1 / 100 : ℝ) ^ (i.val + 1)) ^ 2 :=
                          Finset.sum_le_sum hrest_le
                    _ = (tailSet.card : ℝ) * ((1 / 100 : ℝ) ^ (i.val + 1)) ^ 2 := by simp
                    _ ≤ 7 * ((1 / 100 : ℝ) ^ (i.val + 1)) ^ 2 := by
                          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                          exact_mod_cast hcard_le
        have hstrict_num :
            (99 / 100 : ℝ) ^ 2 * (((1 / 100 : ℝ) ^ i.val) ^ 2 +
              7 * ((1 / 100 : ℝ) ^ (i.val + 1)) ^ 2) <
            ((1 / 100 : ℝ) ^ i.val) ^ 2 := by
          have hp : 0 < ((1 / 100 : ℝ) ^ i.val) ^ 2 := by positivity
          have hstep : ((1 / 100 : ℝ) ^ (i.val + 1)) ^ 2 =
              (1 / 10000 : ℝ) * ((1 / 100 : ℝ) ^ i.val) ^ 2 := by
            rw [pow_succ]; ring
          rw [hstep]
          nlinarith
        exact lt_of_le_of_lt hsum_le hstrict_num
    exact (sq_lt_sq₀ Metric.infDist_nonneg Metric.infDist_nonneg).mp hsq_lt
  have hmaxDet_pos : 0 < maxDet 8 P := by
    have hle := finsetDet_le_maxDet hsubB hcardB
    rw [finsetDet_eq_sq, hvolB] at hle
    exact lt_of_lt_of_le (sq_pos_of_pos hscale_pos) hle
  refine ⟨8, 8, by omega, le_rfl, P, hcardP, hmaxDet_pos, fun V hV ↦ ?_⟩
  have hV_eq : V = rangeFinset had8Basis := hstrict.eq_rangeFinset_of_isGreedyOutput hV
  subst hV_eq
  refine ⟨hvolB.symm ▸ hscale_pos, ?_⟩
  have hprod_pos : 0 < ∏ i ∈ Finset.Icc (2 : ℕ) 8, (1 + Real.sqrt i) :=
    Finset.prod_pos fun i _ ↦ by positivity
  rw [lt_div_iff₀ hprod_pos, hvolB]
  have hmax_ge : (99 / 100 : ℝ) ^ 8 * 4096 * scaleProd ≤ maxVol 8 P := by
    rw [← hvolR]
    exact finsetVol_le_maxVol hsubR hcardR
  calc scaleProd * ∏ i ∈ Finset.Icc (2 : ℕ) 8, (1 + Real.sqrt i)
      < scaleProd * ((99 / 100 : ℝ) ^ 8 * 4096) :=
        mul_lt_mul_of_pos_left had8_prod_bound hscale_pos
    _ = (99 / 100 : ℝ) ^ 8 * 4096 * scaleProd := by ring
    _ ≤ maxVol 8 P := hmax_ge

end OfflineGreedyRefutation

end Papers.arxiv_2309_15286
