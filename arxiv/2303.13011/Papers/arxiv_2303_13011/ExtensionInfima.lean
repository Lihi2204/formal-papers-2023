module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-Chao Ban, Wen-Guei Hu, Guan-Yu Lai,
   "The entropy structures of axial products on $\mathbb{N}^d$ and Trees", arXiv:2303.13011
   (v1), https://arxiv.org/abs/2303.13011v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2303_13011.FullAxialExtension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Infima and Permutation-Matrix Characterization (`arXiv:2303.13011v1`, Section 3.1)

This module formalizes Theorem 3.2 (`banaxialextension.tex` lines 463--475) of:
Jung-Chao Ban, Wen-Guei Hu, and Guan-Yu Lai,
*"The entropy structures of axial products on $\mathbb{N}^d$ and Trees"*, `arXiv:2303.13011v1`.

## Main results

* **Theorem 3.2** (`projCard_mono_of_subset`, `not_exists_projCard_zero_eq_and_one_eq_one`,
  `theorem_3_2_part1_disproof_full_root_alphabet`, `theorem_3_2_part1_disproof_nonempty_lt`,
  `theorem_3_2_part1_disproof_nonempty_eq`, `theorem_3_2_part1_repaired`, `constSubshift`,
  `theorem_3_2_part2`, `theorem_3_2_part2_subalphabet_counterexample`, `theorem_3_2_part3`):
  projection monotonicity $|\mathcal{P}(\Delta_0, Y)| \le |\mathcal{P}(\Delta_n, Y)|$,
  the counterexamples, exact infimum disproofs, and sharp repair for Theorem 3.2(1), the constant
  $k$-point subshift witness, infimum $\frac{r \log k}{d}$ under the full root-alphabet condition,
  and subalphabet counterexample for Theorem 3.2(2), and the permutation-matrix characterization
  for irreducible SFTs in Theorem 3.2(3).
-/

public section

noncomputable section

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

namespace Papers.arxiv_2303_13011

/-! ### 1. Projection monotonicity and Theorem 3.2(1)--(2) -/

/-- **Projection monotonicity**: if $F_1 \subseteq F_2$ are finite windows in $G$, then for any
configuration set $Y \subseteq G \to A$ over a finite alphabet $A$,
$|\mathcal{P}(F_1, Y)| \le |\mathcal{P}(F_2, Y)|$. -/
theorem projCard_mono_of_subset {G A : Type*} [Finite A] {F₁ F₂ : Finset G} (hF : F₁ ⊆ F₂)
    (Y : Set (G → A)) :
    projCard F₁ Y ≤ projCard F₂ Y := by
  cases nonempty_fintype A; classical
  rw [projCard_def, projCard_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let restrict : admissibleBlocks Y F₂ → admissibleBlocks Y F₁ := fun p ↦
    ⟨fun g ↦ p.1 ⟨g.1, hF g.2⟩, by
      rcases mem_admissibleBlocks_iff.mp p.2 with ⟨y, hy, hpy⟩
      exact mem_admissibleBlocks_iff.mpr ⟨y, hy, funext fun g ↦ congrFun hpy ⟨g.1, hF g.2⟩⟩⟩
  have hsurj : Function.Surjective restrict := by
    rintro ⟨q, hq⟩
    rcases mem_admissibleBlocks_iff.mp hq with ⟨y, hy, rfl⟩
    exact ⟨⟨fun g ↦ y g.1, mem_admissibleBlocks_iff.mpr ⟨y, hy, rfl⟩⟩, rfl⟩
  exact Fintype.card_le_of_surjective restrict hsurj

/-- Inclusion of tree balls $\Delta_m \subseteq \Delta_n$ for $m \le n$. -/
theorem treeBall_mono (d : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    treeBall d m ⊆ treeBall d n := fun _ hg ↦
  mem_treeBall.mpr (le_trans (mem_treeBall.mp hg) hmn)

/-- Monotonicity of $|\mathcal{P}(\Delta_m, Y)| \le |\mathcal{P}(\Delta_n, Y)|$ for $m \le n$. -/
theorem projCard_treeBall_mono {d : ℕ} {A : Type*} [Finite A] {m n : ℕ} (hmn : m ≤ n)
    (Y : Set (FreeMonoid (Fin d) → A)) :
    projCard (treeBall d m) Y ≤ projCard (treeBall d n) Y :=
  projCard_mono_of_subset (treeBall_mono d hmn) Y

/-- For every $n \in \mathbb{N}$ and $Y \subseteq \mathcal{T}_d \to A$,
$|\mathcal{P}(\Delta_0, Y)| \le |\mathcal{P}(\Delta_n, Y)|$. -/
theorem projCard_treeBall_zero_le {d : ℕ} {A : Type*} [Finite A] (n : ℕ)
    (Y : Set (FreeMonoid (Fin d) → A)) :
    projCard (treeBall d 0) Y ≤ projCard (treeBall d n) Y :=
  projCard_treeBall_mono (Nat.zero_le n) Y

private theorem hasSum_one_div_pow_add_two {d : ℕ} (hd : 2 ≤ d) :
    HasSum (fun j : ℕ ↦ (1 : ℝ) / ((d : ℝ) ^ (j + 2)))
      (1 / ((d : ℝ) * ((d : ℝ) - 1))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith
  have hinv_lt : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hgeom := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hd_pos.le) hinv_lt).mul_left
    ((1 : ℝ) / (d : ℝ) ^ 2)
  have hval : (1 : ℝ) / (d : ℝ) ^ 2 * (1 - (d : ℝ)⁻¹)⁻¹ =
      1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
    have h1 : (1 : ℝ) - (d : ℝ)⁻¹ = ((d : ℝ) - 1) / (d : ℝ) := by
      rw [sub_div, div_self hd_pos.ne', one_div]
    rw [h1, inv_div]; field_simp [hd_pos.ne', hd1_pos.ne']
  have hfun : (fun j : ℕ ↦ (1 : ℝ) / (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ j) =
      fun j : ℕ ↦ (1 : ℝ) / ((d : ℝ) ^ (j + 2)) := by
    ext j; rw [pow_add, inv_pow]; ring
  rw [← hval, ← hfun]; exact hgeom

private theorem mul_sub_one_mul_tsum_const_div_pow_add_two {d : ℕ} (hd : 2 ≤ d) (r : ℕ)
    (C : ℝ) :
    (r : ℝ) * ((d : ℝ) - 1) * (∑' j : ℕ, C / ((d : ℝ) ^ (j + 2))) =
      (r : ℝ) * C / (d : ℝ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith
  have hsum := ((hasSum_one_div_pow_add_two hd).mul_left C).tsum_eq
  have heq : (fun j : ℕ ↦ C / ((d : ℝ) ^ (j + 2))) =
      fun j : ℕ ↦ C * ((1 : ℝ) / ((d : ℝ) ^ (j + 2))) := by ext j; ring
  rw [heq, hsum]; field_simp [hd_ne, hd1_ne]

/-- **Counterexample to the literal global-projection reading of Theorem 3.2(1)**
(`banaxialextension.tex` line 472): for $k \ge 2$, no global configuration set
$Y \subseteq \mathcal{T}_{d-r} \to \mathrm{Fin}\ k$ can simultaneously have
$|\mathcal{P}(\Delta_0, Y)| = k$ and $|\mathcal{P}(\Delta_1, Y)| = 1$. -/
theorem not_exists_projCard_zero_eq_and_one_eq_one {d r k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ Y : Set (FreeMonoid (Fin (d - r)) → Fin k),
      projCard (treeBall (d - r) 0) Y = k ∧ projCard (treeBall (d - r) 1) Y = 1 := by
  rintro ⟨Y, h0, h1⟩
  have hle := projCard_treeBall_zero_le 1 Y
  omega

/-- If $|\mathcal{P}(\Delta_0, \times_{i=1}^{d-r} X_i)| \ge k \ge 1$, then
$h(E^r \times_{i=1}^{d-r} X_i) \ge \frac{r \log k}{d}$. -/
theorem treeEntropy_ge_of_projCard_zero_ge {d r k : ℕ} {A : Type*} [Finite A]
    (hd : 2 ≤ d) (hr : 1 ≤ r) (h : r ≤ d) (hk : 1 ≤ k)
    (X : Fin (d - r) → Set (ℕ → A))
    (h0 : k ≤ projCard (treeBall (d - r) 0) (treeAxialProduct X)) :
    (r : ℝ) * Real.log k / (d : ℝ) ≤ treeEntropy (fullTreeAxialExtension d r X) := by
  have hne : (treeAxialProduct X).Nonempty := by
    by_contra hemp
    have hzero : projCard (treeBall (d - r) 0) (treeAxialProduct X) = 0 := by
      rw [Set.not_nonempty_iff_eq_empty.mp hemp]
      simp [projCard_def, admissibleBlocks_empty]
    omega
  rw [theorem_3_1_part2 hd hr h X hne,
    ← mul_sub_one_mul_tsum_const_div_pow_add_two hd r (Real.log k)]
  have hcoef : 0 ≤ (r : ℝ) * ((d : ℝ) - 1) :=
    mul_nonneg (Nat.cast_nonneg r)
      (by have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith)
  refine mul_le_mul_of_nonneg_left ?_ hcoef
  have hsum_const : Summable (fun j : ℕ ↦ Real.log k / ((d : ℝ) ^ (j + 2))) := by
    have heq : (fun j : ℕ ↦ Real.log k / ((d : ℝ) ^ (j + 2))) =
        fun j : ℕ ↦ Real.log k * ((1 : ℝ) / ((d : ℝ) ^ (j + 2))) := by ext j; ring
    rw [heq]; exact (hasSum_one_div_pow_add_two hd).summable.mul_left (Real.log k)
  refine hsum_const.tsum_le_tsum (fun j ↦ ?_)
    (summable_log_projCard_div_pow hd hr (treeAxialProduct X))
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ (j + 2) := pow_pos (Nat.cast_pos.mpr (by omega)) (j + 2)
  refine div_le_div_of_nonneg_right ?_ hd_pos.le
  exact Real.log_le_log (Nat.cast_pos.mpr (by omega))
    (Nat.cast_le.mpr (le_trans h0 (projCard_treeBall_zero_le j (treeAxialProduct X))))

/-- Strict inequality $\frac{r(d-1)\log k}{d^2} < \frac{r \log k}{d} \le
h(E^r \times_{i=1}^{d-r} X_i)$ whenever $k \ge 2$ and
$|\mathcal{P}(\Delta_0, \times_{i=1}^{d-r} X_i)| = k$. -/
theorem treeEntropy_gt_part1_formula_of_projCard_zero_eq {d r k : ℕ}
    (hd : 2 ≤ d) (hr : 1 ≤ r) (h : r ≤ d) (hk : 2 ≤ k)
    (X : Fin (d - r) → Set (ℕ → Fin k))
    (h0 : projCard (treeBall (d - r) 0) (treeAxialProduct X) = k) :
    (r : ℝ) * ((d : ℝ) - 1) * Real.log k / ((d : ℝ) ^ 2) <
      treeEntropy (fullTreeAxialExtension d r X) := by
  have hge := treeEntropy_ge_of_projCard_zero_ge (k := k) hd hr h (by omega) X (le_of_eq h0.symm)
  refine lt_of_lt_of_le ?_ hge
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log k := Real.log_pos (by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk; linarith)
  have hdiff :
      (r : ℝ) * Real.log k / (d : ℝ) -
        (r : ℝ) * ((d : ℝ) - 1) * Real.log k / ((d : ℝ) ^ 2) =
      (r : ℝ) * Real.log k / ((d : ℝ) ^ 2) := by
    field_simp [hd_pos.ne']; ring
  have hpos : 0 < (r : ℝ) * Real.log k / ((d : ℝ) ^ 2) :=
    div_pos (mul_pos hr_pos hlog_pos) (pow_pos hd_pos 2)
  linarith

/-- The tree axial extension entropy series functional
$H(c) = r(d - 1) \sum_{j=0}^\infty \frac{\log(c_j)}{d^{j+2}}$ applied to a complexity sequence
$c : \mathbb{N} \to \mathbb{N}$ (`banaxialextension.tex` lines 412, 472). -/
@[nolint defsWithUnderscore]
def complexityEntropySeries (d r : ℕ) (c : ℕ → ℕ) : ℝ :=
  (r : ℝ) * ((d : ℝ) - 1) * ∑' j : ℕ, Real.log (c j) / ((d : ℝ) ^ (j + 2))

/-- Definitional expansion of `complexityEntropySeries`. -/
theorem complexityEntropySeries_def (d r : ℕ) (c : ℕ → ℕ) :
    complexityEntropySeries d r c =
      (r : ℝ) * ((d : ℝ) - 1) * ∑' j : ℕ, Real.log (c j) / ((d : ℝ) ^ (j + 2)) := by rfl

/-- **Sharp repair of Theorem 3.2(1)** (`banaxialextension.tex` lines 466, 472):
over the set of complexity sequences $c : \mathbb{N} \to \mathbb{N}$ satisfying the proof's stated
conditions $c(0) = k$ and $1 \le c(n) \le k^{|\Delta_n(\mathcal{T}_{d-r})|}$ for all $n \ge 1$,
the infimum of the entropy series $r(d-1) \sum_{j=0}^\infty \frac{\log(c_j)}{d^{j+2}}$ equals
$\frac{r(d-1)\log k}{d^2}$, attained by $c(0) = k$ and $c(n) = 1$ for $n \ge 1$. -/
theorem theorem_3_2_part1_repaired {d r k : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    sInf (complexityEntropySeries d r ''
      {c : ℕ → ℕ | c 0 = k ∧ ∀ n ≥ 1, 1 ≤ c n ∧ c n ≤ k ^ (treeBall (d - r) n).card}) =
        (r : ℝ) * ((d : ℝ) - 1) * Real.log k / ((d : ℝ) ^ 2) := by
  let c₀ : ℕ → ℕ := fun j ↦ if j = 0 then k else 1
  have hc₀_mem :
      c₀ ∈ {c : ℕ → ℕ | c 0 = k ∧ ∀ n ≥ 1, 1 ≤ c n ∧ c n ≤ k ^ (treeBall (d - r) n).card} := by
    refine ⟨rfl, fun n hn ↦ ?_⟩
    have hn0 : n ≠ 0 := by omega
    simp only [c₀, hn0, ↓reduceIte, le_refl, true_and]
    exact Nat.one_le_pow _ _ hk
  have hc₀_val :
      complexityEntropySeries d r c₀ =
        (r : ℝ) * ((d : ℝ) - 1) * Real.log k / ((d : ℝ) ^ 2) := by
    rw [complexityEntropySeries_def, tsum_eq_single 0]
    · simp only [c₀, ↓reduceIte, zero_add]; ring
    · intro j hj; simp [c₀, hj]
  have hcoef : 0 ≤ (r : ℝ) * ((d : ℝ) - 1) :=
    mul_nonneg (Nat.cast_nonneg r)
      (by have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith)
  apply le_antisymm
  · rw [← hc₀_val]
    refine csInf_le ⟨0, ?_⟩ ⟨c₀, hc₀_mem, rfl⟩
    rintro _ ⟨c, -, rfl⟩
    rw [complexityEntropySeries_def]
    exact mul_nonneg hcoef (tsum_nonneg fun j ↦
      div_nonneg (Real.log_natCast_nonneg (c j)) (pow_nonneg (Nat.cast_nonneg d) (j + 2)))
  · refine le_csInf ⟨complexityEntropySeries d r c₀, c₀, hc₀_mem, rfl⟩ ?_
    rintro _ ⟨c, ⟨hc0, hcn⟩, rfl⟩
    rw [← hc₀_val, complexityEntropySeries_def, complexityEntropySeries_def]
    refine mul_le_mul_of_nonneg_left ?_ hcoef
    have hsum_c₀ : Summable (fun j : ℕ ↦ Real.log (c₀ j) / ((d : ℝ) ^ (j + 2))) :=
      summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by
        rw [Finset.mem_singleton] at hj; simp [c₀, hj]
    have hsum_c : Summable (fun j : ℕ ↦ Real.log (c j) / ((d : ℝ) ^ (j + 2))) :=
      summable_log_div_pow_of_le_pow_card (k := k) hd hr c fun j ↦ by
        rcases eq_or_ne j 0 with rfl | hj0
        · simp [hc0]
        · exact (hcn j (by omega)).2
    refine hsum_c₀.tsum_le_tsum (fun j ↦ ?_) hsum_c
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [c₀, hc0]
    · simp only [c₀, hj0, ↓reduceIte, Nat.cast_one, Real.log_one, zero_div]
      exact div_nonneg (Real.log_natCast_nonneg (c j)) (pow_nonneg (Nat.cast_nonneg d) (j + 2))

/-- The $k$-point constant subshift $\{0^\infty, \dots, (k-1)^\infty\} \subseteq
(\mathrm{Fin}\ k)^{\mathbb{N}}$ (`banaxialextension.tex` line 473). -/
@[nolint defsWithUnderscore]
def constSubshift (k : ℕ) : Subshift (Fin k) ℕ where
  carrier := {x : ℕ → Fin k | ∀ n : ℕ, x n = x 0}
  isClosed := by
    have heq : {x : ℕ → Fin k | ∀ n : ℕ, x n = x 0} =
        ⋂ n : ℕ, (fun x : ℕ → Fin k ↦ (x n, x 0)) ⁻¹' {p : Fin k × Fin k | p.1 = p.2} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun n ↦ (isClosed_discrete _).preimage
      ((continuous_apply n).prodMk (continuous_apply 0))
  mapsTo m x hx n := by
    dsimp at hx ⊢
    rw [hx (m + n), hx m]

/-- Definitional expansion of `constSubshift`. -/
theorem constSubshift_def (k : ℕ) :
    (constSubshift k : Set (ℕ → Fin k)) = {x : ℕ → Fin k | ∀ n : ℕ, x n = x 0} := by rfl

/-- Membership characterization for `constSubshift k`. -/
@[simp]
theorem mem_constSubshift_iff {k : ℕ} {x : ℕ → Fin k} :
    x ∈ constSubshift k ↔ ∀ n : ℕ, x n = x 0 := Iff.rfl

private theorem mem_treeAxialProduct_constSubshift_iff {m k : ℕ}
    {t : FreeMonoid (Fin m) → Fin k} :
    t ∈ treeAxialProduct (fun _ : Fin m ↦ (constSubshift k : Set (ℕ → Fin k))) ↔
      ∀ w : FreeMonoid (Fin m), t w = t 1 := by
  rw [mem_treeAxialProduct_iff]
  constructor
  · intro ht w
    have hstep : ∀ (g : FreeMonoid (Fin m)) (i : Fin m), t (g * FreeMonoid.of i) = t g :=
      fun g i ↦ by simpa [treeRay_apply] using (mem_constSubshift_iff.mp (ht g i)) 1
    have hlist : ∀ (l : List (Fin m)) (g : FreeMonoid (Fin m)),
        t (g * FreeMonoid.ofList l) = t g := by
      intro l
      induction l with
      | nil => intro g; simp
      | cons i l ih =>
        intro g
        have hcons : g * FreeMonoid.ofList (i :: l) =
            (g * FreeMonoid.of i) * FreeMonoid.ofList l := FreeMonoid.ext (by simp)
        rw [hcons, ih (g * FreeMonoid.of i), hstep g i]
    simpa using hlist w.toList 1
  · intro ht g i
    rw [SetLike.mem_coe, mem_constSubshift_iff]
    intro n; simp only [treeRay_apply, ht]

private def constSubshiftTreeBallEquiv (m k n : ℕ) :
    admissibleBlocks
      (treeAxialProduct (fun _ : Fin m ↦ (constSubshift k : Set (ℕ → Fin k))))
      (treeBall m n) ≃ Fin k where
  toFun p := p.1 ⟨1, one_mem_treeBall m n⟩
  invFun a :=
    ⟨fun _ ↦ a, mem_admissibleBlocks_iff.mpr
      ⟨fun _ ↦ a, mem_treeAxialProduct_constSubshift_iff.mpr fun _ ↦ rfl, rfl⟩⟩
  left_inv p := by
    rcases mem_admissibleBlocks_iff.mp p.2 with ⟨t, ht, hpt⟩
    have hconst := mem_treeAxialProduct_constSubshift_iff.mp ht
    refine Subtype.ext (funext fun w ↦ ?_)
    dsimp; rw [← congrFun hpt w, ← congrFun hpt ⟨1, one_mem_treeBall m n⟩, hconst w.1]
  right_inv _ := rfl

/-- For the constant $k$-point subshift $X_1 = \dots = X_m = \{0^\infty, \dots, (k-1)^\infty\}$,
$|\mathcal{P}(\Delta_n, \times_{i=1}^m X_i)| = k$ for every $n \in \mathbb{N}$
(`banaxialextension.tex` line 473). -/
theorem projCard_treeBall_constSubshift (m k n : ℕ) :
    projCard (treeBall m n)
      (treeAxialProduct (fun _ : Fin m ↦ (constSubshift k : Set (ℕ → Fin k)))) = k := by
  rw [projCard_def, Nat.card_congr (constSubshiftTreeBallEquiv m k n), Nat.card_fin]

/-- For the constant $k$-point subshift $X_1 = \dots = X_{d-r} = \{0^\infty, \dots, (k-1)^\infty\}$,
$h(E^r \times_{i=1}^{d-r} X_i) = \frac{r \log k}{d}$ (`banaxialextension.tex` line 473). -/
theorem treeEntropy_fullTreeAxialExtension_constSubshift {d r k : ℕ}
    (hd : 2 ≤ d) (hr : 1 ≤ r) (h : r ≤ d) (hk : 1 ≤ k) :
    HasTreeEntropy
      (fullTreeAxialExtension d r (fun _ ↦ (constSubshift k : Set (ℕ → Fin k))))
      ((r : ℝ) * Real.log k / (d : ℝ)) ∧
    treeEntropy
      (fullTreeAxialExtension d r (fun _ ↦ (constSubshift k : Set (ℕ → Fin k)))) =
      (r : ℝ) * Real.log k / (d : ℝ) := by
  have hne :
      (treeAxialProduct (fun _ : Fin (d - r) ↦ (constSubshift k : Set (ℕ → Fin k)))).Nonempty :=
    ⟨fun _ ↦ ⟨0, hk⟩, mem_treeAxialProduct_constSubshift_iff.mpr fun _ ↦ rfl⟩
  have hhas := hasTreeEntropy_fullTreeAxialExtension hd hr h
    (fun _ ↦ (constSubshift k : Set (ℕ → Fin k))) hne
  simp only [projCard_treeBall_constSubshift] at hhas
  rw [mul_sub_one_mul_tsum_const_div_pow_add_two hd r (Real.log k)] at hhas
  exact ⟨hhas, hhas.treeEntropy_eq⟩

/-- **Theorem 3.2(2)** (`banaxialextension.tex` lines 467, 473):
for $d \ge 2$, $1 \le r \le d$, and $k \ge 1$, the infimum of $h(E^r \times_{i=1}^{d-r} X_i)$
over all subshift families $X_1, \dots, X_{d-r} \subseteq (\mathrm{Fin}\ k)^{\mathbb{N}}$ with full
root alphabet $|\mathcal{P}(\Delta_0, \times_{i=1}^{d-r} X_i)| = k$ equals
$\frac{r \log k}{d}$. -/
theorem theorem_3_2_part2 {d r k : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (h : r ≤ d) (hk : 1 ≤ k) :
    sInf ((fun X : Fin (d - r) → Subshift (Fin k) ℕ ↦
      treeEntropy (fullTreeAxialExtension d r (fun i ↦ (X i : Set (ℕ → Fin k))))) ''
      {X : Fin (d - r) → Subshift (Fin k) ℕ |
        projCard (treeBall (d - r) 0)
          (treeAxialProduct (fun i ↦ (X i : Set (ℕ → Fin k)))) = k}) =
      (r : ℝ) * Real.log k / (d : ℝ) := by
  let X₀ : Fin (d - r) → Subshift (Fin k) ℕ := fun _ ↦ constSubshift k
  have hX₀_mem :
      X₀ ∈ {X : Fin (d - r) → Subshift (Fin k) ℕ |
        projCard (treeBall (d - r) 0)
          (treeAxialProduct (fun i ↦ (X i : Set (ℕ → Fin k)))) = k} :=
    projCard_treeBall_constSubshift (d - r) k 0
  have hX₀_val :
      treeEntropy (fullTreeAxialExtension d r (fun i ↦ (X₀ i : Set (ℕ → Fin k)))) =
        (r : ℝ) * Real.log k / (d : ℝ) :=
    (treeEntropy_fullTreeAxialExtension_constSubshift hd hr h hk).2
  apply le_antisymm
  · rw [← hX₀_val]
    refine csInf_le ⟨(r : ℝ) * Real.log k / (d : ℝ), ?_⟩ ⟨X₀, hX₀_mem, rfl⟩
    rintro _ ⟨X, hX, rfl⟩
    exact treeEntropy_ge_of_projCard_zero_ge hd hr h hk
      (fun i ↦ (X i : Set (ℕ → Fin k))) (le_of_eq hX.symm)
  · refine le_csInf ⟨_, X₀, hX₀_mem, rfl⟩ ?_
    rintro _ ⟨X, hX, rfl⟩
    exact treeEntropy_ge_of_projCard_zero_ge hd hr h hk
      (fun i ↦ (X i : Set (ℕ → Fin k))) (le_of_eq hX.symm)

private def singletonConstSubshift {k : ℕ} (a₀ : Fin k) : Subshift (Fin k) ℕ where
  carrier := {fun _ ↦ a₀}
  isClosed := isClosed_singleton
  mapsTo _ _ hx := by rw [Set.mem_singleton_iff] at hx ⊢; subst hx; rfl

private theorem treeEntropy_fullTreeAxialExtension_singleton_const {d r k : ℕ}
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hlt : r < d) (a₀ : Fin k) :
    let X₀ : Fin (d - r) → Set (ℕ → Fin k) := fun _ ↦ {fun _ ↦ a₀}
    (treeAxialProduct X₀).Nonempty ∧
    treeEntropy (fullTreeAxialExtension d r X₀) = 0 := by
  intro X₀
  have hprod_eq : treeAxialProduct X₀ = {fun _ ↦ a₀} := by
    ext t
    simp only [mem_treeAxialProduct_iff, Set.mem_singleton_iff]
    constructor
    · intro ht
      funext w
      have hi : (0 : ℕ) < d - r := by omega
      have hray := ht w ⟨0, hi⟩
      have h0 := congrFun hray 0
      simpa [treeRay_apply] using h0
    · rintro rfl g i
      funext n; rw [treeRay_apply]
  have hne : (treeAxialProduct X₀).Nonempty := by
    rw [hprod_eq]; exact Set.singleton_nonempty _
  have hproj_one : ∀ n : ℕ, projCard (treeBall (d - r) n) (treeAxialProduct X₀) = 1 := by
    intro n
    rw [projCard_def, hprod_eq]
    have heq : admissibleBlocks ({fun _ ↦ a₀} : Set (FreeMonoid (Fin (d - r)) → Fin k))
        (treeBall (d - r) n) = {fun _ ↦ a₀} := by
      ext p
      simp only [mem_admissibleBlocks_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl, rfl⟩; rfl
      · rintro rfl; exact ⟨fun _ ↦ a₀, rfl, rfl⟩
    rw [heq, Nat.card_coe_set_eq, Set.ncard_singleton]
  refine ⟨hne, ?_⟩
  rw [theorem_3_1_part2 hd hr (le_of_lt hlt) X₀ hne]
  simp [hproj_one]

/-- **Subalphabet counterexample to the literal reading of Theorem 3.2(2)**
(`banaxialextension.tex` lines 467, 473): without the full root-alphabet condition
$|\mathcal{P}(\Delta_0, \times_{i=1}^{d-r} X_i)| = k$, for $d \ge 2$, $1 \le r < d$, and
$k \ge 2$, the singleton constant subshift
$X_i = \{0^\infty\} \subseteq (\mathrm{Fin}\ k)^{\mathbb{N}}$ produces a nonempty subshift
$\times_{i=1}^{d-r} X_i$ with entropy $0$, so the infimum over all subshift families with
nonempty axial product equals $0$ and is unequal to $\frac{r \log k}{d}$.
Thus the explicit full root-alphabet condition in `theorem_3_2_part2` is necessary. -/
theorem theorem_3_2_part2_subalphabet_counterexample {d r k : ℕ}
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hlt : r < d) (hk : 2 ≤ k) :
    sInf ((fun X : Fin (d - r) → Subshift (Fin k) ℕ ↦
      treeEntropy (fullTreeAxialExtension d r (fun i ↦ (X i : Set (ℕ → Fin k))))) ''
      {X : Fin (d - r) → Subshift (Fin k) ℕ |
        (treeAxialProduct (fun i ↦ (X i : Set (ℕ → Fin k)))).Nonempty}) = 0 ∧
    sInf ((fun X : Fin (d - r) → Subshift (Fin k) ℕ ↦
      treeEntropy (fullTreeAxialExtension d r (fun i ↦ (X i : Set (ℕ → Fin k))))) ''
      {X : Fin (d - r) → Subshift (Fin k) ℕ |
        (treeAxialProduct (fun i ↦ (X i : Set (ℕ → Fin k)))).Nonempty}) ≠
      (r : ℝ) * Real.log k / (d : ℝ) := by
  let a₀ : Fin k := ⟨0, by omega⟩
  let S₀ : Fin (d - r) → Subshift (Fin k) ℕ := fun _ ↦ singletonConstSubshift a₀
  obtain ⟨hS₀_mem, hS₀_val⟩ := treeEntropy_fullTreeAxialExtension_singleton_const hd hr hlt a₀
  have hnonneg :
      ∀ X ∈ {X : Fin (d - r) → Subshift (Fin k) ℕ |
        (treeAxialProduct (fun i ↦ (X i : Set (ℕ → Fin k)))).Nonempty},
        0 ≤ treeEntropy (fullTreeAxialExtension d r (fun i ↦ (X i : Set (ℕ → Fin k)))) := by
    intro X hX
    rw [theorem_3_1_part2 hd hr (le_of_lt hlt) _ hX]
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg r) ?_) (tsum_nonneg fun j ↦
      div_nonneg (Real.log_natCast_nonneg _) (pow_nonneg (Nat.cast_nonneg d) (j + 2)))
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  have hsInf :
      sInf ((fun X : Fin (d - r) → Subshift (Fin k) ℕ ↦
        treeEntropy (fullTreeAxialExtension d r (fun i ↦ (X i : Set (ℕ → Fin k))))) ''
        {X : Fin (d - r) → Subshift (Fin k) ℕ |
          (treeAxialProduct (fun i ↦ (X i : Set (ℕ → Fin k)))).Nonempty}) = 0 := by
    apply le_antisymm
    · rw [← hS₀_val]
      refine csInf_le ⟨0, ?_⟩ ⟨S₀, hS₀_mem, rfl⟩
      rintro _ ⟨X, hX, rfl⟩
      exact hnonneg X hX
    · refine le_csInf ⟨_, S₀, hS₀_mem, rfl⟩ ?_
      rintro _ ⟨X, hX, rfl⟩
      exact hnonneg X hX
  refine ⟨hsInf, ?_⟩
  rw [hsInf]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log k := Real.log_pos (by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk; linarith)
  exact ne_of_lt (div_pos (mul_pos hr_pos hlog_pos) hd_pos)

/-- **Disproof of Theorem 3.2(1) under the full root-alphabet condition**
(`banaxialextension.tex` lines 465--466, 472): for $d \ge 2$, $1 \le r \le d$, and $k \ge 2$,
the infimum of $h(E^r \times_{i=1}^{d-r} X_i)$ over all families
$X_1, \dots, X_{d-r} \subseteq (\mathrm{Fin}\ k)^{\mathbb{N}}$ with
$|\mathcal{P}(\Delta_0, \times_{i=1}^{d-r} X_i)| = k$ equals $\frac{r \log k}{d}$ and is
unequal to $\frac{r(d-1)\log k}{d^2}$. -/
theorem theorem_3_2_part1_disproof_full_root_alphabet {d r k : ℕ}
    (hd : 2 ≤ d) (hr : 1 ≤ r) (h : r ≤ d) (hk : 2 ≤ k) :
    sInf ((fun X : Fin (d - r) → Set (ℕ → Fin k) ↦
      treeEntropy (fullTreeAxialExtension d r X)) ''
      {X : Fin (d - r) → Set (ℕ → Fin k) |
        projCard (treeBall (d - r) 0) (treeAxialProduct X) = k}) =
      (r : ℝ) * Real.log k / (d : ℝ) ∧
    sInf ((fun X : Fin (d - r) → Set (ℕ → Fin k) ↦
      treeEntropy (fullTreeAxialExtension d r X)) ''
      {X : Fin (d - r) → Set (ℕ → Fin k) |
        projCard (treeBall (d - r) 0) (treeAxialProduct X) = k}) ≠
      (r : ℝ) * ((d : ℝ) - 1) * Real.log k / ((d : ℝ) ^ 2) := by
  let X₀ : Fin (d - r) → Set (ℕ → Fin k) := fun _ ↦ (constSubshift k : Set (ℕ → Fin k))
  have hX₀_mem :
      X₀ ∈ {X : Fin (d - r) → Set (ℕ → Fin k) |
        projCard (treeBall (d - r) 0) (treeAxialProduct X) = k} :=
    projCard_treeBall_constSubshift (d - r) k 0
  have hX₀_val :
      treeEntropy (fullTreeAxialExtension d r X₀) = (r : ℝ) * Real.log k / (d : ℝ) :=
    (treeEntropy_fullTreeAxialExtension_constSubshift hd hr h (by omega)).2
  have hsInf :
      sInf ((fun X : Fin (d - r) → Set (ℕ → Fin k) ↦
        treeEntropy (fullTreeAxialExtension d r X)) ''
        {X : Fin (d - r) → Set (ℕ → Fin k) |
          projCard (treeBall (d - r) 0) (treeAxialProduct X) = k}) =
        (r : ℝ) * Real.log k / (d : ℝ) := by
    apply le_antisymm
    · rw [← hX₀_val]
      refine csInf_le ⟨(r : ℝ) * Real.log k / (d : ℝ), ?_⟩ ⟨X₀, hX₀_mem, rfl⟩
      rintro _ ⟨X, hX, rfl⟩
      exact treeEntropy_ge_of_projCard_zero_ge hd hr h (by omega) X (le_of_eq hX.symm)
    · refine le_csInf ⟨_, X₀, hX₀_mem, rfl⟩ ?_
      rintro _ ⟨X, hX, rfl⟩
      exact treeEntropy_ge_of_projCard_zero_ge hd hr h (by omega) X (le_of_eq hX.symm)
  refine ⟨hsInf, ?_⟩
  rw [hsInf, ← hX₀_val]
  exact ne_of_gt (treeEntropy_gt_part1_formula_of_projCard_zero_eq hd hr h hk X₀ hX₀_mem)

/-- **Disproof of Theorem 3.2(1) under nonemptiness alone ($1 \le r < d$)**
(`banaxialextension.tex` lines 465--466): for $d \ge 2$, $1 \le r < d$, and $k \ge 2$, the infimum
of $h(E^r \times_{i=1}^{d-r} X_i)$ over all families
$X_1, \dots, X_{d-r} \subseteq (\mathrm{Fin}\ k)^{\mathbb{N}}$ with nonempty axial product
$\times_{i=1}^{d-r} X_i$ equals $0$ (attained by the singleton family $X_i = \{0^\infty\}$) and is
unequal to $\frac{r(d-1)\log k}{d^2}$. -/
theorem theorem_3_2_part1_disproof_nonempty_lt {d r k : ℕ}
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hlt : r < d) (hk : 2 ≤ k) :
    sInf ((fun X : Fin (d - r) → Set (ℕ → Fin k) ↦
      treeEntropy (fullTreeAxialExtension d r X)) ''
      {X : Fin (d - r) → Set (ℕ → Fin k) | (treeAxialProduct X).Nonempty}) = 0 ∧
    sInf ((fun X : Fin (d - r) → Set (ℕ → Fin k) ↦
      treeEntropy (fullTreeAxialExtension d r X)) ''
      {X : Fin (d - r) → Set (ℕ → Fin k) | (treeAxialProduct X).Nonempty}) ≠
      (r : ℝ) * ((d : ℝ) - 1) * Real.log k / ((d : ℝ) ^ 2) := by
  let a₀ : Fin k := ⟨0, by omega⟩
  let X₀ : Fin (d - r) → Set (ℕ → Fin k) := fun _ ↦ {fun _ ↦ a₀}
  obtain ⟨hX₀_mem, hX₀_val⟩ := treeEntropy_fullTreeAxialExtension_singleton_const hd hr hlt a₀
  have hnonneg : ∀ X ∈ {X : Fin (d - r) → Set (ℕ → Fin k) | (treeAxialProduct X).Nonempty},
      0 ≤ treeEntropy (fullTreeAxialExtension d r X) := by
    intro X hX
    rw [theorem_3_1_part2 hd hr (le_of_lt hlt) X hX]
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg r) ?_) (tsum_nonneg fun j ↦
      div_nonneg (Real.log_natCast_nonneg _) (pow_nonneg (Nat.cast_nonneg d) (j + 2)))
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  have hsInf :
      sInf ((fun X : Fin (d - r) → Set (ℕ → Fin k) ↦
        treeEntropy (fullTreeAxialExtension d r X)) ''
        {X : Fin (d - r) → Set (ℕ → Fin k) | (treeAxialProduct X).Nonempty}) = 0 := by
    apply le_antisymm
    · rw [← hX₀_val]
      refine csInf_le ⟨0, ?_⟩ ⟨X₀, hX₀_mem, rfl⟩
      rintro _ ⟨X, hX, rfl⟩
      exact hnonneg X hX
    · refine le_csInf ⟨_, X₀, hX₀_mem, rfl⟩ ?_
      rintro _ ⟨X, hX, rfl⟩
      exact hnonneg X hX
  refine ⟨hsInf, ?_⟩
  rw [hsInf]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log k := Real.log_pos (by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk; linarith)
  exact ne_of_lt (div_pos (mul_pos (mul_pos hr_pos hd1_pos) hlog_pos) (pow_pos hd_pos 2))

/-- **Disproof of Theorem 3.2(1) under nonemptiness alone ($r = d$)**
(`banaxialextension.tex` lines 465--466): for $d \ge 2$ and $k \ge 2$, when $r = d$ the full
extension $E^d$ has entropy $\log k$ identically, so the infimum over all nonempty families equals
$\log k$ and is unequal to $\frac{d(d-1)\log k}{d^2}$. -/
theorem theorem_3_2_part1_disproof_nonempty_eq {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    sInf ((fun X : Fin (d - d) → Set (ℕ → Fin k) ↦
      treeEntropy (fullTreeAxialExtension d d X)) ''
      {X : Fin (d - d) → Set (ℕ → Fin k) | (treeAxialProduct X).Nonempty}) = Real.log k ∧
    sInf ((fun X : Fin (d - d) → Set (ℕ → Fin k) ↦
      treeEntropy (fullTreeAxialExtension d d X)) ''
      {X : Fin (d - d) → Set (ℕ → Fin k) | (treeAxialProduct X).Nonempty}) ≠
      (d : ℝ) * ((d : ℝ) - 1) * Real.log k / ((d : ℝ) ^ 2) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let X₀ : Fin (d - d) → Set (ℕ → Fin k) := fun _ ↦ Set.univ
  have hX₀_mem :
      X₀ ∈ {X : Fin (d - d) → Set (ℕ → Fin k) | (treeAxialProduct X).Nonempty} := by
    refine ⟨fun _ ↦ ⟨0, by omega⟩, ?_⟩
    rw [mem_treeAxialProduct_iff]
    intro _ i; exact Fin.elim0 (Fin.cast (Nat.sub_self d) i)
  have hval : ∀ X : Fin (d - d) → Set (ℕ → Fin k),
      treeEntropy (fullTreeAxialExtension d d X) = Real.log k := fun X ↦ by
    simpa [Nat.card_fin] using (treeEntropy_fullTreeAxialExtension_self hd X).2
  have hsInf :
      sInf ((fun X : Fin (d - d) → Set (ℕ → Fin k) ↦
        treeEntropy (fullTreeAxialExtension d d X)) ''
        {X : Fin (d - d) → Set (ℕ → Fin k) | (treeAxialProduct X).Nonempty}) = Real.log k := by
    apply le_antisymm
    · rw [← hval X₀]
      refine csInf_le ⟨Real.log k, ?_⟩ ⟨X₀, hX₀_mem, rfl⟩
      rintro _ ⟨X, -, rfl⟩
      exact le_of_eq (hval X).symm
    · refine le_csInf ⟨_, X₀, hX₀_mem, rfl⟩ ?_
      rintro _ ⟨X, -, rfl⟩
      exact le_of_eq (hval X).symm
  refine ⟨hsInf, ?_⟩
  rw [hsInf]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log k := Real.log_pos (by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk; linarith)
  have hdiff :
      Real.log k - (d : ℝ) * ((d : ℝ) - 1) * Real.log k / ((d : ℝ) ^ 2) =
        Real.log k / (d : ℝ) := by
    field_simp [hd_pos.ne']; ring
  have hgt : (d : ℝ) * ((d : ℝ) - 1) * Real.log k / ((d : ℝ) ^ 2) < Real.log k := by
    linarith [div_pos hlog_pos hd_pos]
  exact ne_of_gt hgt

/-! ### 2. Theorem 3.2(3): Irreducible SFTs and $k$-permutation matrices -/

private theorem exists_one_in_row_of_isIrreducibleNat {k : ℕ} {N : Matrix (Fin k) (Fin k) ℕ}
    (h01 : N.IsZeroOne) (hirr : N.IsIrreducibleNat) (a : Fin k) :
    ∃ b : Fin k, N a b = 1 := by
  obtain ⟨m, hm, hpos⟩ := Matrix.isIrreducibleNat_iff.mp hirr a a
  have hm' : m = (m - 1) + 1 := by omega
  rw [hm', Matrix.natPow_succ'] at hpos
  dsimp [Matrix.mul_apply] at hpos
  have hex : ∃ b : Fin k, N a b ≠ 0 := by
    by_contra! hall; simp [hall] at hpos
  rcases hex with ⟨b, hb⟩
  exact ⟨b, (h01 a b).resolve_left hb⟩

private theorem exists_one_in_col_of_isIrreducibleNat {k : ℕ} {N : Matrix (Fin k) (Fin k) ℕ}
    (h01 : N.IsZeroOne) (hirr : N.IsIrreducibleNat) (b : Fin k) :
    ∃ a : Fin k, N a b = 1 := by
  obtain ⟨m, hm, hpos⟩ := Matrix.isIrreducibleNat_iff.mp hirr b b
  have hm' : m = (m - 1) + 1 := by omega
  rw [hm', Matrix.natPow_succ] at hpos
  dsimp [Matrix.mul_apply] at hpos
  have hex : ∃ a : Fin k, N a b ≠ 0 := by
    by_contra! hall; simp [hall] at hpos
  rcases hex with ⟨a, ha⟩
  exact ⟨a, (h01 a b).resolve_left ha⟩

private theorem one_le_col_sum_of_isIrreducibleNat {k : ℕ} {N : Matrix (Fin k) (Fin k) ℕ}
    (h01 : N.IsZeroOne) (hirr : N.IsIrreducibleNat) (b : Fin k) :
    1 ≤ ∑ a : Fin k, N a b := by
  obtain ⟨a, ha⟩ := exists_one_in_col_of_isIrreducibleNat h01 hirr b
  rw [← ha]
  exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le (N i b)) (Finset.mem_univ a)

private def nextMarkovSym {m k : ℕ} {M : Fin m → Matrix (Fin k) (Fin k) ℕ}
    (hrow : ∀ (i : Fin m) (a : Fin k), ∃ b : Fin k, M i a b = 1)
    (i : Fin m) (a : Fin k) : Fin k :=
  Classical.choose (hrow i a)

private theorem nextMarkovSym_spec {m k : ℕ} {M : Fin m → Matrix (Fin k) (Fin k) ℕ}
    (hrow : ∀ (i : Fin m) (a : Fin k), ∃ b : Fin k, M i a b = 1)
    (i : Fin m) (a : Fin k) :
    M i a (nextMarkovSym hrow i a) = 1 :=
  Classical.choose_spec (hrow i a)

private def defaultMarkovTree {m k : ℕ} {M : Fin m → Matrix (Fin k) (Fin k) ℕ}
    (hrow : ∀ (i : Fin m) (a : Fin k), ∃ b : Fin k, M i a b = 1)
    (a₀ : Fin k) (w : FreeMonoid (Fin m)) : Fin k :=
  w.toList.foldl (fun s j ↦ nextMarkovSym hrow j s) a₀

private theorem defaultMarkovTree_mul_of {m k : ℕ} {M : Fin m → Matrix (Fin k) (Fin k) ℕ}
    (hrow : ∀ (i : Fin m) (a : Fin k), ∃ b : Fin k, M i a b = 1) (a₀ : Fin k)
    (w : FreeMonoid (Fin m)) (j : Fin m) :
    defaultMarkovTree hrow a₀ (w * FreeMonoid.of j) =
      nextMarkovSym hrow j (defaultMarkovTree hrow a₀ w) := by
  dsimp [defaultMarkovTree]; rw [List.foldl_append]; rfl

private theorem defaultMarkovTree_mem {m k : ℕ} {M : Fin m → Matrix (Fin k) (Fin k) ℕ}
    (hrow : ∀ (i : Fin m) (a : Fin k), ∃ b : Fin k, M i a b = 1) (a₀ : Fin k) :
    defaultMarkovTree hrow a₀ ∈
      treeAxialProduct (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k))) := by
  rw [mem_treeAxialProduct_iff]
  intro g j
  rw [SetLike.mem_coe, mem_oneSidedMarkovShift_iff]
  intro n
  simp only [treeRay_apply, pow_succ, ← mul_assoc, defaultMarkovTree_mul_of]
  exact nextMarkovSym_spec hrow j _

private def branchMarkovTreeList {m k : ℕ} {M : Fin m → Matrix (Fin k) (Fin k) ℕ}
    (hrow : ∀ (i : Fin m) (a : Fin k), ∃ b : Fin k, M i a b = 1)
    (a₀ : Fin k) (i₀ : Fin m) (b₀ : Fin k) : List (Fin m) → Fin k
  | [] => a₀
  | i :: l =>
    l.foldl (fun s j ↦ nextMarkovSym hrow j s)
      (if i = i₀ then b₀ else nextMarkovSym hrow i a₀)

private def branchMarkovTree {m k : ℕ} {M : Fin m → Matrix (Fin k) (Fin k) ℕ}
    (hrow : ∀ (i : Fin m) (a : Fin k), ∃ b : Fin k, M i a b = 1)
    (a₀ : Fin k) (i₀ : Fin m) (b₀ : Fin k) (w : FreeMonoid (Fin m)) : Fin k :=
  branchMarkovTreeList hrow a₀ i₀ b₀ w.toList

private theorem branchMarkovTree_of_self {m k : ℕ} {M : Fin m → Matrix (Fin k) (Fin k) ℕ}
    (hrow : ∀ (i : Fin m) (a : Fin k), ∃ b : Fin k, M i a b = 1)
    (a₀ : Fin k) (i₀ : Fin m) (b₀ : Fin k) :
    branchMarkovTree hrow a₀ i₀ b₀ (FreeMonoid.of i₀) = b₀ := by
  dsimp [branchMarkovTree, branchMarkovTreeList]; simp

private theorem branchMarkovTree_mem {m k : ℕ} {M : Fin m → Matrix (Fin k) (Fin k) ℕ}
    (hrow : ∀ (i : Fin m) (a : Fin k), ∃ b : Fin k, M i a b = 1)
    (a₀ : Fin k) (i₀ : Fin m) (b₀ : Fin k) (hb₀ : M i₀ a₀ b₀ = 1) :
    branchMarkovTree hrow a₀ i₀ b₀ ∈
      treeAxialProduct (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k))) := by
  have hstep : ∀ (l : List (Fin m)) (j : Fin m),
      M j (branchMarkovTreeList hrow a₀ i₀ b₀ l)
        (branchMarkovTreeList hrow a₀ i₀ b₀ (l ++ [j])) = 1 := by
    intro l j
    rcases l with _ | ⟨i, l⟩
    · dsimp [branchMarkovTreeList]
      split_ifs with hj
      · subst hj; exact hb₀
      · exact nextMarkovSym_spec hrow j a₀
    · dsimp [branchMarkovTreeList]; rw [List.foldl_append]; dsimp
      exact nextMarkovSym_spec hrow j _
  rw [mem_treeAxialProduct_iff]
  intro g j
  rw [SetLike.mem_coe, mem_oneSidedMarkovShift_iff]
  intro n
  simp only [treeRay_apply, pow_succ, ← mul_assoc]
  exact hstep (g * (FreeMonoid.of j) ^ n).toList j

private def markovTreeBallZeroEquiv {m k : ℕ} {M : Fin m → Matrix (Fin k) (Fin k) ℕ}
    (hrow : ∀ (i : Fin m) (a : Fin k), ∃ b : Fin k, M i a b = 1) :
    admissibleBlocks
      (treeAxialProduct (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k))))
      (treeBall m 0) ≃ Fin k where
  toFun p := p.1 ⟨1, one_mem_treeBall m 0⟩
  invFun a :=
    ⟨fun _ ↦ a, mem_admissibleBlocks_iff.mpr
      ⟨defaultMarkovTree hrow a, defaultMarkovTree_mem hrow a, by
        ext ⟨w, hw⟩
        have hw1 : w = 1 := by simpa [treeBall_zero] using hw
        subst hw1; rfl⟩⟩
  left_inv p := by
    refine Subtype.ext (funext fun ⟨w, hw⟩ ↦ ?_)
    have hw1 : w = 1 := by simpa [treeBall_zero] using hw
    subst hw1; rfl
  right_inv _ := rfl

/-- For any family of transition matrices $M_1, \dots, M_m$ in which every row has at least one
`1` (in particular for irreducible binary matrices), every root symbol $a \in \mathrm{Fin}\ k$
extends to a global tree configuration, so $|\mathcal{P}(\Delta_0, \times_{i=1}^m X_{M_i})| = k$
(`banaxialextension.tex` line 474). -/
theorem projCard_treeBall_zero_markovShift {m k : ℕ} {M : Fin m → Matrix (Fin k) (Fin k) ℕ}
    (hrow : ∀ (i : Fin m) (a : Fin k), ∃ b : Fin k, M i a b = 1) :
    projCard (treeBall m 0)
      (treeAxialProduct (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) = k := by
  rw [projCard_def, Nat.card_congr (markovTreeBallZeroEquiv hrow), Nat.card_fin]

private theorem eq_of_isPermutationMatrix_apply_eq_one {k : ℕ} {N : Matrix (Fin k) (Fin k) ℕ}
    (hperm : Matrix.IsPermutationMatrix N) {a b₁ b₂ : Fin k}
    (hb₁ : N a b₁ = 1) (hb₂ : N a b₂ = 1) : b₁ = b₂ := by
  rcases ((Matrix.isPermutationMatrix_iff_unique_one N).mp hperm).1 a with ⟨j, -, hj0⟩
  by_contra hne
  by_cases h1 : b₁ = j
  · subst h1
    have := hj0 b₂ (Ne.symm hne)
    omega
  · have := hj0 b₁ h1
    omega

private theorem eq_defaultMarkovTree_of_isPermutationMatrix {m k : ℕ}
    {M : Fin m → Matrix (Fin k) (Fin k) ℕ}
    (hperm : ∀ i : Fin m, Matrix.IsPermutationMatrix (M i))
    (hrow : ∀ (i : Fin m) (a : Fin k), ∃ b : Fin k, M i a b = 1)
    {t : FreeMonoid (Fin m) → Fin k}
    (ht : t ∈ treeAxialProduct (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) :
    t = defaultMarkovTree hrow (t 1) := by
  have hstep : ∀ (g : FreeMonoid (Fin m)) (i : Fin m),
      t (g * FreeMonoid.of i) = nextMarkovSym hrow i (t g) := by
    intro g i
    have h1 : M i (t g) (t (g * FreeMonoid.of i)) = 1 := by
      have hray := mem_oneSidedMarkovShift_iff.mp ((mem_treeAxialProduct_iff.mp ht) g i) 0
      simpa [treeRay_apply] using hray
    exact eq_of_isPermutationMatrix_apply_eq_one (hperm i) h1 (nextMarkovSym_spec hrow i (t g))
  have hlist : ∀ (l : List (Fin m)) (g : FreeMonoid (Fin m)),
      t (g * FreeMonoid.ofList l) =
        l.foldl (fun s j ↦ nextMarkovSym hrow j s) (t g) := by
    intro l
    induction l with
    | nil => intro g; simp
    | cons i l ih =>
      intro g
      have hcons : g * FreeMonoid.ofList (i :: l) =
          (g * FreeMonoid.of i) * FreeMonoid.ofList l := FreeMonoid.ext (by simp)
      rw [hcons, ih (g * FreeMonoid.of i), hstep g i]; rfl
  funext w
  have hw := hlist w.toList 1
  rw [one_mul, FreeMonoid.ofList_toList] at hw
  exact hw

/-- If $M_1, \dots, M_m$ are $k$-permutation matrices, then
$|\mathcal{P}(\Delta_n, \times_{i=1}^m X_{M_i})| = k$ for every $n \in \mathbb{N}$
(`banaxialextension.tex` line 474). -/
theorem projCard_treeBall_markovShift_of_isPermutationMatrix {m k : ℕ}
    {M : Fin m → Matrix (Fin k) (Fin k) ℕ}
    (hperm : ∀ i : Fin m, Matrix.IsPermutationMatrix (M i)) (n : ℕ) :
    projCard (treeBall m n)
      (treeAxialProduct (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) = k := by
  have hrow : ∀ (i : Fin m) (a : Fin k), ∃ b : Fin k, M i a b = 1 := by
    intro i a
    rcases ((Matrix.isPermutationMatrix_iff_unique_one (M i)).mp (hperm i)).1 a with ⟨b, hb, -⟩
    exact ⟨b, hb⟩
  let e : admissibleBlocks
      (treeAxialProduct (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k))))
      (treeBall m n) ≃ Fin k :=
    { toFun := fun p ↦ p.1 ⟨1, one_mem_treeBall m n⟩
      invFun := fun a ↦
        ⟨fun w ↦ defaultMarkovTree hrow a w.1,
          mem_admissibleBlocks_iff.mpr
            ⟨defaultMarkovTree hrow a, defaultMarkovTree_mem hrow a, rfl⟩⟩
      left_inv := fun p ↦ by
        rcases mem_admissibleBlocks_iff.mp p.2 with ⟨t, ht, hpt⟩
        have heq := eq_defaultMarkovTree_of_isPermutationMatrix hperm hrow ht
        refine Subtype.ext (funext fun w ↦ ?_)
        dsimp
        rw [← congrFun hpt w, ← congrFun hpt ⟨1, one_mem_treeBall m n⟩]
        exact (congrFun heq w.1).symm
      right_inv := fun a ↦ rfl }
  rw [projCard_def, Nat.card_congr e, Nat.card_fin]

private theorem isPermutationMatrix_of_projCard_treeBall_one_eq {m k : ℕ}
    {M : Fin m → Matrix (Fin k) (Fin k) ℕ}
    (h01 : ∀ i : Fin m, (M i).IsZeroOne) (hirr : ∀ i : Fin m, (M i).IsIrreducibleNat)
    (hcard1 : projCard (treeBall m 1)
      (treeAxialProduct (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) = k) :
    ∀ i : Fin m, Matrix.IsPermutationMatrix (M i) := by
  classical
  let Y := treeAxialProduct (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))
  have hrow : ∀ (i : Fin m) (a : Fin k), ∃ b : Fin k, M i a b = 1 :=
    fun i a ↦ exists_one_in_row_of_isIrreducibleNat (h01 i) (hirr i) a
  have hcard0 : projCard (treeBall m 0) Y = k := projCard_treeBall_zero_markovShift hrow
  let restrict : admissibleBlocks Y (treeBall m 1) → admissibleBlocks Y (treeBall m 0) :=
    fun p ↦
      ⟨fun g ↦ p.1 ⟨g.1, treeBall_mono m (Nat.zero_le 1) g.2⟩, by
        rcases mem_admissibleBlocks_iff.mp p.2 with ⟨y, hy, hpy⟩
        exact mem_admissibleBlocks_iff.mpr ⟨y, hy,
          funext fun g ↦ congrFun hpy ⟨g.1, treeBall_mono m (Nat.zero_le 1) g.2⟩⟩⟩
  have hsurj : Function.Surjective restrict := by
    rintro ⟨q, hq⟩
    rcases mem_admissibleBlocks_iff.mp hq with ⟨y, hy, rfl⟩
    exact ⟨⟨fun g ↦ y g.1, mem_admissibleBlocks_iff.mpr ⟨y, hy, rfl⟩⟩, rfl⟩
  have hfeq :
      Fintype.card (admissibleBlocks Y (treeBall m 1)) =
        Fintype.card (admissibleBlocks Y (treeBall m 0)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← projCard_def, ← projCard_def,
      hcard1, hcard0]
  have hinj : Function.Injective restrict :=
    ((Fintype.bijective_iff_surjective_and_card restrict).mpr ⟨hsurj, hfeq⟩).1
  intro i₀
  have huniq : ∀ (a₀ b : Fin k), M i₀ a₀ b = if b = nextMarkovSym hrow i₀ a₀ then 1 else 0 := by
    intro a₀ b
    split_ifs with hb
    · subst hb; exact nextMarkovSym_spec hrow i₀ a₀
    · refine (h01 i₀ a₀ b).resolve_right fun hb1 ↦ hb ?_
      let t₁ := branchMarkovTree hrow a₀ i₀ b
      let t₂ := branchMarkovTree hrow a₀ i₀ (nextMarkovSym hrow i₀ a₀)
      let p₁ : admissibleBlocks Y (treeBall m 1) :=
        ⟨fun w ↦ t₁ w.1,
          mem_admissibleBlocks_iff.mpr ⟨t₁, branchMarkovTree_mem hrow a₀ i₀ b hb1, rfl⟩⟩
      let p₂ : admissibleBlocks Y (treeBall m 1) :=
        ⟨fun w ↦ t₂ w.1, mem_admissibleBlocks_iff.mpr
          ⟨t₂, branchMarkovTree_mem hrow a₀ i₀ _ (nextMarkovSym_spec hrow i₀ a₀), rfl⟩⟩
      have hreq : restrict p₁ = restrict p₂ := by
        refine Subtype.ext (funext fun ⟨w, hw⟩ ↦ ?_)
        have hw1 : w = 1 := by simpa [treeBall_zero] using hw
        subst hw1; rfl
      have hpeq : p₁ = p₂ := hinj hreq
      have hof_mem : FreeMonoid.of i₀ ∈ treeBall m 1 := by simp [mem_treeBall]
      have hval := congrFun (congrArg Subtype.val hpeq) ⟨FreeMonoid.of i₀, hof_mem⟩
      simpa [p₁, p₂, t₁, t₂, branchMarkovTree_of_self] using hval
  have hrow_sum : ∀ a : Fin k, ∑ b : Fin k, M i₀ a b = 1 := fun a ↦ by simp [huniq a]
  have hcol_le : ∀ b ∈ (Finset.univ : Finset (Fin k)), 1 ≤ ∑ a : Fin k, M i₀ a b :=
    fun b _ ↦ one_le_col_sum_of_isIrreducibleNat (h01 i₀) (hirr i₀) b
  have hsum_eq :
      ∑ b ∈ (Finset.univ : Finset (Fin k)), (1 : ℕ) =
        ∑ b ∈ (Finset.univ : Finset (Fin k)), ∑ a : Fin k, M i₀ a b := by
    rw [Finset.sum_comm]; simp [hrow_sum]
  have hcol_sum : ∀ b : Fin k, ∑ a : Fin k, M i₀ a b = 1 := fun b ↦
    ((Finset.sum_eq_sum_iff_of_le hcol_le).mp hsum_eq b (Finset.mem_univ b)).symm
  rw [Matrix.isPermutationMatrix_iff_unique_one]
  refine ⟨fun a ↦ ⟨nextMarkovSym hrow i₀ a, nextMarkovSym_spec hrow i₀ a, fun b hb ↦ by
    simp [huniq a b, hb]⟩, fun b ↦ ?_⟩
  have hex : ∃ a : Fin k, M i₀ a b = 1 := by
    have hsum := hcol_sum b
    have hex0 : ∃ a : Fin k, M i₀ a b ≠ 0 := by
      by_contra! hall; simp [hall] at hsum
    rcases hex0 with ⟨a, ha⟩
    exact ⟨a, (h01 i₀ a b).resolve_left ha⟩
  rcases hex with ⟨a, hab⟩
  refine ⟨a, hab, fun a' ha' ↦ ?_⟩
  refine (h01 i₀ a' b).resolve_right fun ha'1 ↦ ?_
  have hle : M i₀ a b + M i₀ a' b ≤ ∑ c : Fin k, M i₀ c b :=
    Finset.add_le_sum (f := fun c ↦ M i₀ c b) (fun c _ ↦ Nat.zero_le _)
      (Finset.mem_univ a) (Finset.mem_univ a') (Ne.symm ha')
  have hsum := hcol_sum b
  omega

/-- **Theorem 3.2(3)** (`banaxialextension.tex` lines 468, 474):
for $d \ge 2$, $1 \le r \le d$, $k \ge 1$, and irreducible binary transition matrices
$M_1, \dots, M_{d-r} \in \{0, 1\}^{k \times k}$,
$$h(E^r \times_{i=1}^{d-r} X_{M_i}) = \frac{r \log k}{d}
  \iff \forall i \in \mathrm{Fin}\ (d - r),\ \mathrm{Matrix.IsPermutationMatrix}(M_i).$$ -/
theorem theorem_3_2_part3 {d r k : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (h : r ≤ d) (hk : 1 ≤ k)
    (M : Fin (d - r) → Matrix (Fin k) (Fin k) ℕ)
    (h01 : ∀ i : Fin (d - r), (M i).IsZeroOne)
    (hirr : ∀ i : Fin (d - r), (M i).IsIrreducibleNat) :
    treeEntropy
      (fullTreeAxialExtension d r
        (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) =
      (r : ℝ) * Real.log k / (d : ℝ) ↔
        ∀ i : Fin (d - r), Matrix.IsPermutationMatrix (M i) := by
  let X : Fin (d - r) → Set (ℕ → Fin k) :=
    fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k))
  have hrow : ∀ (i : Fin (d - r)) (a : Fin k), ∃ b : Fin k, M i a b = 1 :=
    fun i a ↦ exists_one_in_row_of_isIrreducibleNat (h01 i) (hirr i) a
  have hne : (treeAxialProduct X).Nonempty :=
    ⟨defaultMarkovTree hrow ⟨0, hk⟩, defaultMarkovTree_mem hrow ⟨0, hk⟩⟩
  have hcard0 : projCard (treeBall (d - r) 0) (treeAxialProduct X) = k :=
    projCard_treeBall_zero_markovShift hrow
  constructor
  · intro hent
    refine isPermutationMatrix_of_projCard_treeBall_one_eq h01 hirr ?_
    by_contra hne1
    change ¬ projCard (treeBall (d - r) 1) (treeAxialProduct X) = k at hne1
    have hgt1 : k < projCard (treeBall (d - r) 1) (treeAxialProduct X) := by
      have hle1 : k ≤ projCard (treeBall (d - r) 1) (treeAxialProduct X) :=
        le_of_eq_of_le hcard0.symm (projCard_treeBall_zero_le 1 (treeAxialProduct X))
      omega
    have hsum_const : Summable (fun j : ℕ ↦ Real.log k / ((d : ℝ) ^ (j + 2))) := by
      have heq : (fun j : ℕ ↦ Real.log k / ((d : ℝ) ^ (j + 2))) =
          fun j : ℕ ↦ Real.log k * ((1 : ℝ) / ((d : ℝ) ^ (j + 2))) := by ext j; ring
      rw [heq]; exact (hasSum_one_div_pow_add_two hd).summable.mul_left (Real.log k)
    have hsum_proj := summable_log_projCard_div_pow hd hr (treeAxialProduct X)
    have hle_term : ∀ j : ℕ,
        Real.log k / ((d : ℝ) ^ (j + 2)) ≤
          Real.log (projCard (treeBall (d - r) j) (treeAxialProduct X)) /
            ((d : ℝ) ^ (j + 2)) := by
      intro j
      have hd_pos : (0 : ℝ) < (d : ℝ) ^ (j + 2) := pow_pos (Nat.cast_pos.mpr (by omega)) (j + 2)
      refine div_le_div_of_nonneg_right ?_ hd_pos.le
      have hkj : k ≤ projCard (treeBall (d - r) j) (treeAxialProduct X) :=
        le_of_eq_of_le hcard0.symm (projCard_treeBall_zero_le j (treeAxialProduct X))
      exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hkj)
    have hlt_term1 :
        Real.log k / ((d : ℝ) ^ (1 + 2)) <
          Real.log (projCard (treeBall (d - r) 1) (treeAxialProduct X)) /
            ((d : ℝ) ^ (1 + 2)) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) ^ (1 + 2) := pow_pos (Nat.cast_pos.mpr (by omega)) 3
      exact div_lt_div_of_pos_right
        (Real.log_lt_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_lt.mpr hgt1)) hd_pos
    have htsum_lt :
        (∑' j : ℕ, Real.log k / ((d : ℝ) ^ (j + 2))) <
          ∑' j : ℕ,
            Real.log (projCard (treeBall (d - r) j) (treeAxialProduct X)) /
              ((d : ℝ) ^ (j + 2)) :=
      hsum_const.tsum_lt_tsum hle_term hlt_term1 hsum_proj
    have hcoef_pos : 0 < (r : ℝ) * ((d : ℝ) - 1) :=
      mul_pos (Nat.cast_pos.mpr (by omega))
        (by have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith)
    have hent_gt :
        (r : ℝ) * Real.log k / (d : ℝ) <
          treeEntropy (fullTreeAxialExtension d r X) := by
      rw [theorem_3_1_part2 hd hr h X hne,
        ← mul_sub_one_mul_tsum_const_div_pow_add_two hd r (Real.log k)]
      exact mul_lt_mul_of_pos_left htsum_lt hcoef_pos
    exact ne_of_gt hent_gt hent
  · intro hperm
    rw [theorem_3_1_part2 hd hr h X hne]
    simp only [X, projCard_treeBall_markovShift_of_isPermutationMatrix hperm]
    exact mul_sub_one_mul_tsum_const_div_pow_add_two hd r (Real.log k)

end Papers.arxiv_2303_13011
