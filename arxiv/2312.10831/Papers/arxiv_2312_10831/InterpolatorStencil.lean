module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Braverman and Han L. Gan,
   "Steady-state Dirichlet approximation of the Wright-Fisher model using the prelimit generator
   comparison approach of Stein's method", arXiv:2312.10831 (v1), https://arxiv.org/abs/2312.10831.
   Original paper copyright (c) 2023 Anton Braverman and Han L. Gan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2312_10831.InterpolatorDerivs

/-!
# Subset Stencil Localization, Modified Differences, and Grid-Point Derivative Formula

Subset stencil localization (`interiorStencilGrid`, repaired convex-hull localization theorem, and
explicit 2D errata counterexample) together with the modified forward difference operators
$\widetilde{\Delta}_i^{(m)}$ and $\widetilde{\Delta}^{\bm{a}}$ and the exact lattice-point
derivative formula (`\label{lem:dform}`) for the degree-7 Hermite spline interpolator
(`arXiv:2312.10831v1`, `Prelimit_WF.tex`), proved entirely under
standard Lean axioms.

## Main declarations

- **Subset stencil interface and convex-hull counterexample** (`\label{thm:interpolant_def}`):
  `interiorStencilGrid`, `interpOp_eqOn_of_gridFloor_mem_interiorStencilGrid`,
  `interpolant_convexHull_errata_counterexample`.
- **Modified difference operators** (`\label{lem:dform}`): `tildeFwdDiff`, `tildeFwdDiff_comm`,
  `abs_tildeFwdDiff_le`, `multiTildeFwdDiff`, `multiTildeFwdDiff_update_zero`,
  `multiTildeFwdDiff_single`, `abs_multiTildeFwdDiff_le`.
- **Grid-point and floor-point derivative formulas** (`\label{lem:dform}`):
  `multiPartDeriv_interpOp_gridPoint`, `multiPartDeriv_interpOp_gridFloor`.

## Source correspondence

- `Prelimit_WF.tex` (`arXiv:2312.10831v1`): Appendix A
  (`\label{thm:interpolant_def}`, `\label{lem:dform}`).

## Formalization notes

- For $d \ge 2$ and a convex set $K \subset \mathbb{R}^d$, membership
  $\bm{x} \in \mathrm{Conv}(K_4)$ does not in general imply
  $\delta \lfloor \bm{x} / \delta \rfloor \in K_4$ (or even $\in K$).
  `interpolant_convexHull_errata_counterexample` constructs an explicit two-dimensional
  counterexample showing that $Af(\bm{x})$ on $\mathrm{Conv}(K_4)$ is not determined by $f$ on
  $K \cap \delta\mathbb{Z}^d$ without the repaired floor-in-$K_4$ hypothesis.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2312_10831

/-! ### Subset stencil interface and 2D convex-hull counterexample -/

/-- The interior stencil grid $K_4$ of lattice points $\bm{u} \in K \cap \delta \mathbb{Z}^d$
whose entire $5^d$ forward stencil lies in $K \cap \delta \mathbb{Z}^d$. -/
def interiorStencilGrid {d : ℕ} (δ : ℝ) (Kset : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {u ∈ Kset ∩ scaledGrid d δ |
    ∀ idx : Fin d → Fin 5,
      gridPoint δ (gridFloor δ u + fun j ↦ (idx j : ℤ)) ∈ Kset ∩ scaledGrid d δ}

/-- Definitional expansion of `interiorStencilGrid`. -/
theorem interiorStencilGrid_def {d : ℕ} (δ : ℝ) (Kset : Set (Fin d → ℝ)) :
    interiorStencilGrid δ Kset =
      {u ∈ Kset ∩ scaledGrid d δ |
        ∀ idx : Fin d → Fin 5,
          gridPoint δ (gridFloor δ u + fun j ↦ (idx j : ℤ)) ∈ Kset ∩ scaledGrid d δ} := by rfl

/-- Membership characterization for `interiorStencilGrid`. -/
@[simp, grind =]
theorem mem_interiorStencilGrid_iff {d : ℕ} {δ : ℝ} {Kset : Set (Fin d → ℝ)}
    {u : Fin d → ℝ} :
    u ∈ interiorStencilGrid δ Kset ↔
      u ∈ Kset ∩ scaledGrid d δ ∧
        ∀ idx : Fin d → Fin 5,
          gridPoint δ (gridFloor δ u + fun j ↦ (idx j : ℤ)) ∈ Kset ∩ scaledGrid d δ := by rfl

/-- Repaired subset localization theorem: if every $\bm{x} \in \mathrm{Conv}(K_4)$ has its lattice
floor $\delta \bm{k}(\bm{x}) \in K_4$, then $Af_1(\bm{x}) = Af_2(\bm{x})$ on $\mathrm{Conv}(K_4)$
whenever $f_1 = f_2$ on $K \cap \delta\mathbb{Z}^d$, and every local stencil point used by the
derivative-difference bound lies in $K \cap \delta\mathbb{Z}^d$. -/
theorem interpOp_eqOn_of_gridFloor_mem_interiorStencilGrid {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {Kset : Set (Fin d → ℝ)} {f₁ f₂ : (Fin d → ℝ) → ℝ}
    (hfloor : ∀ x ∈ convexHull ℝ (interiorStencilGrid δ Kset),
      gridPoint δ (gridFloor δ x) ∈ interiorStencilGrid δ Kset)
    (heq : Set.EqOn f₁ f₂ (Kset ∩ scaledGrid d δ)) :
    (∀ x ∈ convexHull ℝ (interiorStencilGrid δ Kset), interpOp δ f₁ x = interpOp δ f₂ x) ∧
    (∀ x ∈ convexHull ℝ (interiorStencilGrid δ Kset), ∀ (a idx b : Fin d → ℕ),
      (∀ j, idx j + a j ≤ 4) → (∀ j, b j ≤ a j) →
      gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ)) + (fun j ↦ δ * (b j : ℝ)) ∈
        Kset ∩ scaledGrid d δ) := by
  have hsten : ∀ x ∈ convexHull ℝ (interiorStencilGrid δ Kset), ∀ idx : Fin d → Fin 5,
      gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ)) ∈ Kset ∩ scaledGrid d δ := fun x hx idx ↦ by
    have h := (mem_interiorStencilGrid_iff.mp (hfloor x hx)).2 idx
    rwa [gridFloor_gridPoint hδ] at h
  refine ⟨fun x hx ↦ by
      rw [interpOp_def, interpOp_def]
      exact Finset.sum_congr rfl fun idx _ ↦ by rw [heq (hsten x hx idx)],
    fun x hx a idx b hia hb ↦ ?_⟩
  let idx' : Fin d → Fin 5 := fun j ↦ ⟨idx j + b j, by have := hia j; have := hb j; omega⟩
  have hpt : gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ)) + (fun j ↦ δ * (b j : ℝ)) =
      gridPoint δ (gridFloor δ x + fun j ↦ (idx' j : ℤ)) := by
    ext j; simp only [gridPoint_apply, Pi.add_apply, idx']; push_cast; ring
  rw [hpt]; exact hsten x hx idx'

/-- Two-dimensional counterexample to the unguarded convex-hull localization claim: for the convex
region $K = \{(x_0,x_1) : x_0 \ge 0,\ x_1 \ge 0,\ x_0 + x_1 \ge 1\}$ and $\delta = 1$, both
$(0,1)$ and $(1,0)$ lie in $K_4$, their midpoint $(1/2,1/2)$ lies in $\mathrm{Conv}(K_4)$, yet its
floor $(0,0) \notin K$ and two functions agreeing on $K \cap \mathbb{Z}^2$ have distinct
interpolants at $(1/2,1/2)$. -/
theorem interpolant_convexHull_errata_counterexample :
    let Kset : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 + x 1}
    let f₁ : (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
    let f₂ : (Fin 2 → ℝ) → ℝ := Set.indicator {(0 : Fin 2 → ℝ)} (fun _ ↦ 1)
    Convex ℝ Kset ∧
    (![(0 : ℝ), 1] ∈ interiorStencilGrid 1 Kset) ∧
    (![(1 : ℝ), 0] ∈ interiorStencilGrid 1 Kset) ∧
    (![(1 / 2 : ℝ), 1 / 2] ∈ convexHull ℝ (interiorStencilGrid 1 Kset)) ∧
    gridPoint 1 (gridFloor 1 ![(1 / 2 : ℝ), 1 / 2]) = 0 ∧
    ((0 : Fin 2 → ℝ) ∉ Kset) ∧
    Set.EqOn f₁ f₂ (Kset ∩ scaledGrid 2 1) ∧
    interpOp 1 f₁ ![(1 / 2 : ℝ), 1 / 2] ≠ interpOp 1 f₂ ![(1 / 2 : ℝ), 1 / 2] := by
  dsimp only
  let Kset : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 + x 1}
  have hconv : Convex ℝ Kset := fun x hx y hy a b ha hb hab ↦
    ⟨by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx.1, hy.1],
     by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx.2.1, hy.2.1],
     by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx.2.2, hy.2.2]⟩
  have hmem_axis : ∀ (c : Fin 2 → ℤ), 0 ≤ c 0 → 0 ≤ c 1 → 1 ≤ c 0 + c 1 →
      gridPoint 1 c ∈ interiorStencilGrid 1 Kset := fun c hc0 hc1 hsum ↦ by
    have hc0' : (0 : ℝ) ≤ (c 0 : ℝ) := by exact_mod_cast hc0
    have hc1' : (0 : ℝ) ≤ (c 1 : ℝ) := by exact_mod_cast hc1
    have hsum' : (1 : ℝ) ≤ (c 0 : ℝ) + (c 1 : ℝ) := by exact_mod_cast hsum
    refine ⟨⟨⟨by simpa using hc0', by simpa using hc1', by simpa using hsum'⟩,
      gridPoint_mem_scaledGrid 1 c⟩, fun idx ↦ ?_⟩
    rw [gridFloor_gridPoint one_pos]
    refine ⟨⟨?_, ?_, ?_⟩, gridPoint_mem_scaledGrid 1 _⟩
    · simp only [gridPoint_apply, Pi.add_apply, Int.cast_add, Int.cast_natCast, one_mul]
      positivity
    · simp only [gridPoint_apply, Pi.add_apply, Int.cast_add, Int.cast_natCast, one_mul]
      positivity
    · simp only [gridPoint_apply, Pi.add_apply, Int.cast_add, Int.cast_natCast, one_mul]
      linarith [Nat.cast_nonneg (α := ℝ) (idx 0 : ℕ), Nat.cast_nonneg (α := ℝ) (idx 1 : ℕ)]
  have h01 : ![(0 : ℝ), 1] ∈ interiorStencilGrid 1 Kset := by
    convert hmem_axis ![0, 1] (by simp) (by simp) (by simp) using 1
    ext j; fin_cases j <;> simp [gridPoint_apply]
  have h10 : ![(1 : ℝ), 0] ∈ interiorStencilGrid 1 Kset := by
    convert hmem_axis ![1, 0] (by simp) (by simp) (by simp) using 1
    ext j; fin_cases j <;> simp [gridPoint_apply]
  have hmid : ![(1 / 2 : ℝ), 1 / 2] ∈ convexHull ℝ (interiorStencilGrid 1 Kset) := by
    rw [show ![(1 / 2 : ℝ), 1 / 2] = (1 / 2 : ℝ) • ![(0 : ℝ), 1] + (1 / 2 : ℝ) • ![(1 : ℝ), 0] by
      ext j; fin_cases j <;> norm_num]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ h01) (subset_convexHull ℝ _ h10)
      (by norm_num) (by norm_num) (by norm_num)
  have hfl : gridFloor 1 ![(1 / 2 : ℝ), 1 / 2] = 0 := by
    ext j; fin_cases j <;> simp [gridFloor_apply, Int.floor_eq_iff] <;> norm_num
  have h0not : (0 : Fin 2 → ℝ) ∉ Kset := fun h ↦ by have := h.2.2; norm_num at this
  have heq : Set.EqOn (fun _ : Fin 2 → ℝ ↦ (0 : ℝ))
      (Set.indicator {(0 : Fin 2 → ℝ)} (fun _ ↦ (1 : ℝ))) (Kset ∩ scaledGrid 2 1) :=
    fun u hu ↦ by simp [Set.indicator_of_notMem, show u ≠ 0 from fun h ↦ h0not (h ▸ hu.1)]
  have hne_val : interpOp 1 (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) ![(1 / 2 : ℝ), 1 / 2] ≠
      interpOp 1 (Set.indicator {(0 : Fin 2 → ℝ)} (fun _ ↦ (1 : ℝ))) ![(1 / 2 : ℝ), 1 / 2] := by
    rw [interpOp_zero, interpOp_def, hfl, Finset.sum_eq_single (0 : Fin 2 → Fin 5)]
    · have hz : (0 : Fin 2 → ℤ) + (fun j : Fin 2 ↦ ((0 : Fin 2 → Fin 5) j : ℤ)) = 0 := rfl
      rw [hz, gridPoint_zero, Set.indicator_of_mem (Set.mem_singleton _), mul_one]
      simp only [Fin.prod_univ_two, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        interpWeight_def, Int.cast_zero, mul_zero, sub_zero, div_one, eval_interpBasisPoly,
        Fin.val_zero]
      norm_num
    · intro idx _ hne
      have hgp_ne : gridPoint 1 (0 + fun j ↦ (idx j : ℤ)) ≠ 0 := fun h0 ↦ hne <| by
        ext j; have hj := congrFun h0 j
        simp only [gridPoint_apply, Pi.zero_apply, zero_add, one_mul, Int.cast_natCast] at hj
        simpa using Nat.cast_eq_zero.mp hj
      rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hgp_ne), mul_zero]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  exact ⟨hconv, h01, h10, hmid, by rw [hfl, gridPoint_zero], h0not, heq, hne_val⟩

/-! ### Modified difference operators and grid-point derivative formula -/

/-- The modified one-coordinate forward difference operator $\widetilde{\Delta}_i^{(m)}$ for
$m \in \{0, 1, 2, 3\}$ (and $0$ for $m \ge 4$). -/
def tildeFwdDiff {d : ℕ} (δ : ℝ) (i : Fin d) :
    ℕ → ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ
  | 0, f => f
  | 1, f => fun x ↦ stepFwdDiff δ i f x - (1 / 2 : ℝ) * (stepFwdDiff δ i)^[2] f x +
      (1 / 3 : ℝ) * (stepFwdDiff δ i)^[3] f x
  | 2, f => fun x ↦ (stepFwdDiff δ i)^[2] f x - (stepFwdDiff δ i)^[3] f x
  | 3, f => (stepFwdDiff δ i)^[3] f
  | _ + 4, _ => fun _ ↦ 0

/-- Zeroth-order modified difference is the identity. -/
@[simp, grind =]
theorem tildeFwdDiff_zero {d : ℕ} (δ : ℝ) (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    tildeFwdDiff δ i 0 f x = f x := by rfl

/-- First-order modified difference formula
$\widetilde{\Delta}_i^{(1)} = \Delta_i - \frac{1}{2}\Delta_i^2 + \frac{1}{3}\Delta_i^3$. -/
theorem tildeFwdDiff_one {d : ℕ} (δ : ℝ) (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    tildeFwdDiff δ i 1 f x = stepFwdDiff δ i f x - (1 / 2 : ℝ) * (stepFwdDiff δ i)^[2] f x +
      (1 / 3 : ℝ) * (stepFwdDiff δ i)^[3] f x := by rfl

/-- Second-order modified difference formula
$\widetilde{\Delta}_i^{(2)} = \Delta_i^2 - \Delta_i^3$. -/
theorem tildeFwdDiff_two {d : ℕ} (δ : ℝ) (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    tildeFwdDiff δ i 2 f x = (stepFwdDiff δ i)^[2] f x - (stepFwdDiff δ i)^[3] f x := by rfl

/-- Third-order modified difference formula $\widetilde{\Delta}_i^{(3)} = \Delta_i^3$. -/
theorem tildeFwdDiff_three {d : ℕ} (δ : ℝ) (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    tildeFwdDiff δ i 3 f x = (stepFwdDiff δ i)^[3] f x := by rfl

/-- Higher-order ($m \ge 4$) modified differences vanish identically. -/
@[simp, grind =]
theorem tildeFwdDiff_add_four {d : ℕ} (δ : ℝ) (i : Fin d) (m : ℕ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : tildeFwdDiff δ i (m + 4) f x = 0 := by rfl

/-- Modified forward differences map the zero function to $0$. -/
@[simp]
theorem tildeFwdDiff_zero_fun {d : ℕ} (δ : ℝ) (i : Fin d) (m : ℕ) (x : Fin d → ℝ) :
    tildeFwdDiff δ i m (fun _ ↦ (0 : ℝ)) x = 0 := by
  have hz : ∀ n, (stepFwdDiff δ i)^[n] (fun _ ↦ (0 : ℝ)) x = 0 := fun n ↦ by
    rw [← multiFwdDiff_single, multiFwdDiff_zero_fun]
  match m with
  | 0 | _ + 4 => rfl
  | 1 | 2 => simp [tildeFwdDiff, hz]
  | 3 => exact hz 3

/-- Pointwise additivity of `tildeFwdDiff`. -/
theorem tildeFwdDiff_fun_add {d : ℕ} (δ : ℝ) (i : Fin d) (m : ℕ) (f g : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    tildeFwdDiff δ i m (fun y ↦ f y + g y) x =
      tildeFwdDiff δ i m f x + tildeFwdDiff δ i m g x := by
  have ha : ∀ n, (stepFwdDiff δ i)^[n] (fun y ↦ f y + g y) x =
      (stepFwdDiff δ i)^[n] f x + (stepFwdDiff δ i)^[n] g x := fun n ↦ by
    simp only [← multiFwdDiff_single, multiFwdDiff_fun_add]
  match m with
  | 0 => rfl
  | 1 => simp only [tildeFwdDiff, stepFwdDiff_fun_add, ha]; ring
  | 2 => simp only [tildeFwdDiff, ha]; ring
  | 3 => exact ha 3
  | _ + 4 => simp [tildeFwdDiff]

/-- Scalar homogeneity of `tildeFwdDiff`. -/
theorem tildeFwdDiff_const_mul {d : ℕ} (δ : ℝ) (i : Fin d) (m : ℕ) (c : ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    tildeFwdDiff δ i m (fun y ↦ c * f y) x = c * tildeFwdDiff δ i m f x := by
  have hm : ∀ n, (stepFwdDiff δ i)^[n] (fun y ↦ c * f y) x = c * (stepFwdDiff δ i)^[n] f x :=
    fun n ↦ by simp only [← multiFwdDiff_single, multiFwdDiff_const_mul]
  match m with
  | 0 => rfl
  | 1 => simp only [tildeFwdDiff, stepFwdDiff_const_mul, hm]; ring
  | 2 => simp only [tildeFwdDiff, hm]; ring
  | 3 => exact hm 3
  | _ + 4 => simp [tildeFwdDiff]

/-- Pointwise subtractivity of `tildeFwdDiff`. -/
theorem tildeFwdDiff_fun_sub {d : ℕ} (δ : ℝ) (i : Fin d) (m : ℕ) (f g : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    tildeFwdDiff δ i m (fun y ↦ f y - g y) x =
      tildeFwdDiff δ i m f x - tildeFwdDiff δ i m g x := by
  have hneg : (fun y ↦ f y - g y) = fun y ↦ f y + (-1 : ℝ) * g y := by ext y; ring
  rw [hneg, tildeFwdDiff_fun_add, tildeFwdDiff_const_mul]; ring

/-- Modified forward difference operators in different (or identical) coordinates commute. -/
theorem tildeFwdDiff_comm {d : ℕ} (δ : ℝ) (i j : Fin d) (m n : ℕ) (f : (Fin d → ℝ) → ℝ) :
    tildeFwdDiff δ i m (tildeFwdDiff δ j n f) = tildeFwdDiff δ j n (tildeFwdDiff δ i m f) := by
  have hlin : ∀ (l : Fin d) (r : ℕ) (T : ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ)),
      (∀ f₁ f₂, T (fun y ↦ f₁ y + f₂ y) = fun y ↦ T f₁ y + T f₂ y) →
      (∀ c f₁, T (fun y ↦ c * f₁ y) = fun y ↦ c * T f₁ y) →
      (∀ k g, T ((stepFwdDiff δ l)^[k] g) = (stepFwdDiff δ l)^[k] (T g)) →
      ∀ g, T (tildeFwdDiff δ l r g) = tildeFwdDiff δ l r (T g) := fun l r T hadd hmul hcm g ↦ by
    ext x; match r with
    | 0 => rfl
    | 1 =>
      have h1 : tildeFwdDiff δ l 1 g = fun y ↦
          (stepFwdDiff δ l g y + (-1 / 2 : ℝ) * (stepFwdDiff δ l)^[2] g y) +
            (1 / 3 : ℝ) * (stepFwdDiff δ l)^[3] g y := funext fun _ ↦ by
        rw [tildeFwdDiff_one]; ring
      rw [h1, congrFun (hadd _ _) x, congrFun (hadd _ _) x, congrFun (hmul _ _) x,
        congrFun (hmul _ _) x, show T (stepFwdDiff δ l g) x = stepFwdDiff δ l (T g) x from by
          simpa using congrFun (hcm 1 g) x,
        congrFun (hcm 2 g) x, congrFun (hcm 3 g) x, tildeFwdDiff_one]
      ring
    | 2 =>
      have h2 : tildeFwdDiff δ l 2 g = fun y ↦
          (stepFwdDiff δ l)^[2] g y + (-1 : ℝ) * (stepFwdDiff δ l)^[3] g y := funext fun _ ↦ by
        rw [tildeFwdDiff_two]; ring
      rw [h2, congrFun (hadd _ _) x, congrFun (hmul _ _) x, congrFun (hcm 2 g) x,
        congrFun (hcm 3 g) x, tildeFwdDiff_two]
      ring
    | 3 => exact congrFun (hcm 3 g) x
    | k + 4 =>
      have h0 : tildeFwdDiff δ l (k + 4) g = fun _ ↦ (0 : ℝ) := rfl
      rw [h0, tildeFwdDiff_add_four]
      exact congrFun (by simpa using hmul 0 (fun _ ↦ (0 : ℝ))) x
  have hstep : ∀ (l₁ l₂ : Fin d) (k r : ℕ) g,
      (stepFwdDiff δ l₁)^[k] (tildeFwdDiff δ l₂ r g) =
        tildeFwdDiff δ l₂ r ((stepFwdDiff δ l₁)^[k] g) := fun l₁ l₂ k r g ↦
    hlin l₂ r ((stepFwdDiff δ l₁)^[k])
      (fun f₁ f₂ ↦ funext fun x ↦ by simp only [← multiFwdDiff_single, multiFwdDiff_fun_add])
      (fun c f₁ ↦ funext fun x ↦ by simp only [← multiFwdDiff_single, multiFwdDiff_const_mul])
      (fun k' φ ↦ funext fun x ↦ by
        rw [← multiFwdDiff_single,
          show (stepFwdDiff δ l₂)^[k'] φ = multiFwdDiff δ (Pi.single l₂ k') φ from
            funext fun y ↦ (multiFwdDiff_single δ l₂ k' φ y).symm,
          ← multiFwdDiff_add, add_comm, multiFwdDiff_add, multiFwdDiff_single,
          show multiFwdDiff δ (Pi.single l₁ k) φ = (stepFwdDiff δ l₁)^[k] φ from
            funext (multiFwdDiff_single δ l₁ k φ)])
      g
  exact hlin j n (tildeFwdDiff δ i m) (fun f₁ f₂ ↦ funext (tildeFwdDiff_fun_add δ i m f₁ f₂))
    (fun c f₁ ↦ funext (tildeFwdDiff_const_mul δ i m c f₁))
    (fun k φ ↦ (hstep j i k m φ).symm) f

/-- Stencil bound for a single-coordinate modified forward difference $\widetilde{\Delta}_i^{(m)}$:
bounded by $12 M$ whenever $|f(\bm{x} + b\delta\bm{e}_i)| \le M$ for $0 \le b \le 3$. -/
theorem abs_tildeFwdDiff_le {d : ℕ} {δ : ℝ} {i : Fin d} {m : ℕ} {f : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ b : ℕ, b ≤ 3 → |f (x + (δ * (b : ℝ)) • Pi.single i 1)| ≤ M) :
    |tildeFwdDiff δ i m f x| ≤ 12 * M := by
  have hpow : ∀ k ≤ 3, |(stepFwdDiff δ i)^[k] f x| ≤ 2 ^ k * M := fun k hk ↦ by
    rw [← multiFwdDiff_single]
    simpa [multiIdxOrder_single] using abs_multiFwdDiff_le_two_pow_mul (d := d) (δ := δ)
      (a := Pi.single i k) (f := f) (x := x) (M := M) fun b hb ↦ by
        have hpt : (fun l ↦ δ * (b l : ℝ)) = (δ * (b i : ℝ)) • Pi.single i 1 := by
          classical
          ext l; by_cases hli : l = i
          · subst hli; simp
          · have hb0 : b l = 0 := by
              have := hb l
              simp only [Pi.single_eq_of_ne hli, Nat.le_zero] at this
              exact this
            simp [hli, hb0]
        rw [hpt]; exact h (b i) ((hb i).trans (by simpa using hk))
  match m with
  | 0 => have h0 := h 0 (by omega); simp at h0; rw [tildeFwdDiff_zero]; linarith
  | 1 =>
    rw [tildeFwdDiff_one]
    have h1 := hpow 1 (by omega); have h2 := hpow 2 (by omega); have h3 := hpow 3 (by omega)
    rw [Function.iterate_one] at h1
    have ht1 := abs_add_le (stepFwdDiff δ i f x - (1 / 2 : ℝ) * (stepFwdDiff δ i)^[2] f x)
      ((1 / 3 : ℝ) * (stepFwdDiff δ i)^[3] f x)
    have ht2 := abs_sub (stepFwdDiff δ i f x) ((1 / 2 : ℝ) * (stepFwdDiff δ i)^[2] f x)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht2
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)] at ht1
    linarith
  | 2 =>
    rw [tildeFwdDiff_two]
    linarith [abs_sub ((stepFwdDiff δ i)^[2] f x) ((stepFwdDiff δ i)^[3] f x),
      hpow 2 (by omega), hpow 3 (by omega)]
  | 3 => rw [tildeFwdDiff_three]; linarith [hpow 3 (by omega)]
  | _ + 4 => rw [tildeFwdDiff_add_four, abs_zero]; positivity

/-- The multi-index modified forward difference operator
$\widetilde{\Delta}^{\bm{a}} f = \widetilde{\Delta}_{d-1}^{(a_{d-1})} \cdots
\widetilde{\Delta}_0^{(a_0)} f$. -/
def multiTildeFwdDiff {d : ℕ} (δ : ℝ) (a : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  Fin.foldl d (fun g i ↦ tildeFwdDiff δ i (a i) g) f x

/-- Definitional expansion of `multiTildeFwdDiff`. -/
theorem multiTildeFwdDiff_def {d : ℕ} (δ : ℝ) (a : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    multiTildeFwdDiff δ a f x = Fin.foldl d (fun g i ↦ tildeFwdDiff δ i (a i) g) f x := by rfl

private lemma foldl_preserves_rel {α β : Type*} {n : ℕ} (R : α → β → Prop)
    (F₁ : Fin n → α → α) (F₂ : Fin n → β → β)
    (hstep : ∀ i x y, R x y → R (F₁ i x) (F₂ i y))
    {x₀ : α} {y₀ : β} (h0 : R x₀ y₀) :
    R (Fin.foldl n (fun g i ↦ F₁ i g) x₀) (Fin.foldl n (fun g i ↦ F₂ i g) y₀) := by
  induction n generalizing x₀ y₀ with
  | zero => exact h0
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ]
    exact ih (fun i ↦ F₁ i.succ) (fun i ↦ F₂ i.succ) (fun i ↦ hstep i.succ) (hstep 0 x₀ y₀ h0)

/-- Zeroth-order multi-index modified difference is the identity. -/
@[simp, grind =]
theorem multiTildeFwdDiff_zero {d : ℕ} (δ : ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    multiTildeFwdDiff δ 0 f x = f x :=
  congrFun (foldl_preserves_rel Eq (fun i g ↦ tildeFwdDiff δ i 0 g) (fun _ g ↦ g)
    (fun _ _ _ h ↦ h) rfl |>.trans (by
      clear x
      have hid : ∀ (n : ℕ) (g : (Fin d → ℝ) → ℝ), Fin.foldl n (fun φ _ ↦ φ) g = g := fun n ↦ by
        induction n with
        | zero => intro _; rfl
        | succ n ih => intro g; rw [Fin.foldl_succ]; exact ih g
      exact hid d f)) x

/-- Multi-index modified differences map the zero function to $0$. -/
@[simp, grind =]
theorem multiTildeFwdDiff_zero_fun {d : ℕ} (δ : ℝ) (a : Fin d → ℕ) (x : Fin d → ℝ) :
    multiTildeFwdDiff δ a (fun _ ↦ (0 : ℝ)) x = 0 :=
  congrFun (foldl_preserves_rel (fun g (_ : Unit) ↦ g = fun _ ↦ 0)
    (fun i g ↦ tildeFwdDiff δ i (a i) g) (fun _ u ↦ u)
    (fun i _ _ h ↦ by rw [h]; exact funext (tildeFwdDiff_zero_fun δ i (a i)))
    (y₀ := ()) rfl) x

/-- Pointwise additivity of `multiTildeFwdDiff`. -/
theorem multiTildeFwdDiff_fun_add {d : ℕ} (δ : ℝ) (a : Fin d → ℕ) (f g : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    multiTildeFwdDiff δ a (fun y ↦ f y + g y) x =
      multiTildeFwdDiff δ a f x + multiTildeFwdDiff δ a g x := by
  have h := foldl_preserves_rel
    (fun φ (p : ((Fin d → ℝ) → ℝ) × ((Fin d → ℝ) → ℝ)) ↦ φ = fun y ↦ p.1 y + p.2 y)
    (fun i φ ↦ tildeFwdDiff δ i (a i) φ)
    (fun i p ↦ (tildeFwdDiff δ i (a i) p.1, tildeFwdDiff δ i (a i) p.2))
    (fun i _ p hp ↦ hp ▸ funext (tildeFwdDiff_fun_add δ i (a i) p.1 p.2))
    (x₀ := fun y ↦ f y + g y) (y₀ := (f, g)) rfl
  have hfst : ∀ (n : ℕ) (F : Fin n → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ))
      (p : ((Fin d → ℝ) → ℝ) × ((Fin d → ℝ) → ℝ)),
      Fin.foldl n (fun q i ↦ (F i q.1, F i q.2)) p =
        (Fin.foldl n (fun φ i ↦ F i φ) p.1, Fin.foldl n (fun φ i ↦ F i φ) p.2) := fun n ↦ by
    induction n with
    | zero => intro _ _; rfl
    | succ n ih => intro F p; rw [Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_succ]; exact ih _ _
  rw [hfst] at h; exact congrFun h x

/-- Scalar homogeneity of `multiTildeFwdDiff`. -/
theorem multiTildeFwdDiff_const_mul {d : ℕ} (δ : ℝ) (a : Fin d → ℕ) (c : ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    multiTildeFwdDiff δ a (fun y ↦ c * f y) x = c * multiTildeFwdDiff δ a f x :=
  congrFun (foldl_preserves_rel (fun (φ ψ : (Fin d → ℝ) → ℝ) ↦ φ = fun y ↦ c * ψ y)
    (fun i φ ↦ tildeFwdDiff δ i (a i) φ) (fun i ψ ↦ tildeFwdDiff δ i (a i) ψ)
    (fun i _ ψ h ↦ h ▸ funext (tildeFwdDiff_const_mul δ i (a i) c ψ))
    (x₀ := fun y ↦ c * f y) (y₀ := f) rfl) x

/-- Pointwise subtractivity of `multiTildeFwdDiff`. -/
theorem multiTildeFwdDiff_fun_sub {d : ℕ} (δ : ℝ) (a : Fin d → ℕ) (f g : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    multiTildeFwdDiff δ a (fun y ↦ f y - g y) x =
      multiTildeFwdDiff δ a f x - multiTildeFwdDiff δ a g x := by
  have hneg : (fun y ↦ f y - g y) = fun y ↦ f y + (-1 : ℝ) * g y := by ext y; ring
  rw [hneg, multiTildeFwdDiff_fun_add, multiTildeFwdDiff_const_mul]; ring

/-- Single-coordinate peeling for `multiTildeFwdDiff`: factoring out coordinate $i$ commutes with
all remaining coordinates. -/
theorem multiTildeFwdDiff_update_zero {d : ℕ} (δ : ℝ) (a : Fin d → ℕ) (i : Fin d)
    (f : (Fin d → ℝ) → ℝ) :
    multiTildeFwdDiff δ a f =
      tildeFwdDiff δ i (a i) (multiTildeFwdDiff δ (Function.update a i 0) f) := by
  classical
  have hgen : ∀ (n : ℕ) (op : Fin n → ℕ → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ)),
      (∀ k g, op k 0 g = g) →
      (∀ k₁ k₂ m₁ m₂ g, op k₁ m₁ (op k₂ m₂ g) = op k₂ m₂ (op k₁ m₁ g)) →
      ∀ (b : Fin n → ℕ) (k : Fin n) (g : (Fin d → ℝ) → ℝ),
      Fin.foldl n (fun ψ l ↦ op l (b l) ψ) g =
        op k (b k) (Fin.foldl n (fun ψ l ↦ op l (Function.update b k 0 l) ψ) g) := fun n ↦ by
    induction n with
    | zero => intro _ _ _ _ k; exact Fin.elim0 k
    | succ n ih =>
      intro op h0 hcomm b k g
      refine Fin.cases ?_ (fun k' ↦ ?_) k
      · rw [Fin.foldl_succ, Fin.foldl_succ, Function.update_self, h0 0 g]
        simp_rw [Function.update_of_ne (Fin.succ_ne_zero _)]
        exact foldl_preserves_rel (fun φ ψ ↦ φ = op 0 (b 0) ψ)
          (fun l φ ↦ op l.succ (b l.succ) φ) (fun l ψ ↦ op l.succ (b l.succ) ψ)
          (fun l _ ψ h ↦ h ▸ hcomm l.succ 0 (b l.succ) (b 0) ψ) rfl
      · rw [Fin.foldl_succ, Fin.foldl_succ, Function.update_of_ne (Fin.succ_ne_zero k').symm]
        have htail : (fun l : Fin n ↦ Function.update b k'.succ 0 l.succ) =
            Function.update (fun l : Fin n ↦ b l.succ) k' 0 := by
          ext l; by_cases hlk : l = k' <;> simp [hlk, Fin.succ_inj]
        have hfold_eq :
            Fin.foldl n (fun ψ l ↦ op l.succ (Function.update b k'.succ 0 l.succ) ψ)
              (op 0 (b 0) g) =
            Fin.foldl n (fun ψ l ↦ op l.succ (Function.update (fun l ↦ b l.succ) k' 0 l) ψ)
              (op 0 (b 0) g) := by
          congr 1; ext ψ l x
          exact congrFun (congrArg (fun m ↦ op l.succ m ψ) (congrFun htail l)) x
        rw [hfold_eq]
        exact ih (fun l ↦ op l.succ) (fun l ↦ h0 l.succ) (fun l₁ l₂ ↦ hcomm l₁.succ l₂.succ)
          (fun l ↦ b l.succ) k' (op 0 (b 0) g)
  exact hgen d (fun l m g ↦ tildeFwdDiff δ l m g) (fun _ _ ↦ rfl)
    (fun l₁ l₂ m₁ m₂ g ↦ tildeFwdDiff_comm δ l₁ l₂ m₁ m₂ g) a i f

/-- Evaluating `multiTildeFwdDiff` on a single-coordinate multi-index recovers `tildeFwdDiff`. -/
theorem multiTildeFwdDiff_single {d : ℕ} (δ : ℝ) (i : Fin d) (m : ℕ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : multiTildeFwdDiff δ (Pi.single i m) f x = tildeFwdDiff δ i m f x := by
  classical
  rw [multiTildeFwdDiff_update_zero δ (Pi.single i m) i f,
    show Function.update (Pi.single (M := fun _ ↦ ℕ) i m) i 0 = 0 from by
      ext j; by_cases hji : j = i <;> simp [hji], Pi.single_eq_same]
  exact congrFun (congrArg (tildeFwdDiff δ i m) (funext (multiTildeFwdDiff_zero δ f))) x

/-- Uniform stencil bound for `multiTildeFwdDiff`: if $|f(\bm{x} + \delta\bm{b})| \le M$ on the
stencil $0 \le b_j \le 3$, then $|\widetilde{\Delta}^{\bm{a}} f(\bm{x})| \le 12^d M$. -/
theorem abs_multiTildeFwdDiff_le {d : ℕ} {δ : ℝ} {a : Fin d → ℕ} {f : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ b : Fin d → ℕ, (∀ j, b j ≤ 3) → |f (x + fun j ↦ δ * (b j : ℝ))| ≤ M) :
    |multiTildeFwdDiff δ a f x| ≤ 12 ^ d * M := by
  have hstep : ∀ (m : ℕ) (hm : m ≤ d) (y : Fin d → ℝ),
      (∀ b : Fin d → ℕ, (∀ j, b j ≤ 3) → (∀ j : Fin d, m ≤ j.1 → b j = 0) →
        |f (y + fun j ↦ δ * (b j : ℝ))| ≤ M) →
      |multiTildeFwdDiff δ (fun j ↦ if j.1 < m then a j else 0) f y| ≤ 12 ^ m * M := fun m ↦ by
    induction m with
    | zero =>
      intro _ y hy
      simp only [Nat.not_lt_zero, ↓reduceIte, show (fun _ : Fin d ↦ (0 : ℕ)) = 0 from rfl,
        multiTildeFwdDiff_zero, pow_zero, one_mul]
      simpa [show (fun _ : Fin d ↦ (0 : ℝ)) = 0 from rfl] using
        hy 0 (fun _ ↦ Nat.zero_le 3) (fun _ _ ↦ rfl)
    | succ m ih =>
      intro hm y hy
      let i₀ : Fin d := ⟨m, hm⟩
      let a' : Fin d → ℕ := fun j ↦ if j.1 < m + 1 then a j else 0
      have hupd : Function.update a' i₀ 0 = fun j ↦ if j.1 < m then a j else 0 := by
        ext j; by_cases hji : j = i₀
        · subst hji; simp [i₀]
        · have hne : j.1 ≠ m := fun h' ↦ hji (Fin.ext h')
          have hiff : (j.1 < m + 1) ↔ (j.1 < m) :=
            ⟨fun h' ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp h') hne, Nat.lt_succ_of_lt⟩
          rw [Function.update_of_ne hji]; simp only [a', hiff]
      rw [show (fun j : Fin d ↦ if j.1 < m + 1 then a j else 0) = a' from rfl,
        multiTildeFwdDiff_update_zero δ a' i₀ f, hupd, pow_succ', mul_assoc]
      refine abs_tildeFwdDiff_le (M := 12 ^ m * M) (by positivity) fun b₀ hb₀ ↦ ?_
      refine ih (Nat.le_of_lt hm) (y + (δ * (b₀ : ℝ)) • Pi.single i₀ 1) fun b hb hb0 ↦ ?_
      have hpt : (y + (δ * (b₀ : ℝ)) • Pi.single i₀ 1) + (fun j ↦ δ * (b j : ℝ)) =
          y + fun j ↦ δ * ((Function.update b i₀ b₀ j : ℕ) : ℝ) := by
        classical
        ext j; by_cases hji : j = i₀ <;> simp [hji, hb0 i₀ le_rfl]
      rw [hpt]
      exact hy (Function.update b i₀ b₀)
        (fun j ↦ by by_cases hji : j = i₀ <;> simp [hji, hb₀, hb j])
        (fun j hj ↦ by
          have hne : j ≠ i₀ := fun h' ↦ by subst h'; simp [i₀] at hj
          simp [hne, hb0 j (Nat.le_of_succ_le hj)])
  simpa [Fin.is_lt] using hstep d le_rfl x fun b hb _ ↦ h b hb

private lemma multiTildeFwdDiff_cons {d : ℕ} (δ : ℝ) (a : Fin (d + 1) → ℕ)
    (f : (Fin (d + 1) → ℝ) → ℝ) (u : ℝ) (y : Fin d → ℝ) :
    multiTildeFwdDiff δ a f (Fin.cons u y) =
      multiTildeFwdDiff δ (Fin.tail a) (fun z ↦ tildeFwdDiff δ 0 (a 0) f (Fin.cons u z)) y := by
  rw [multiTildeFwdDiff_def, Fin.foldl_succ, multiTildeFwdDiff_def]
  exact foldl_cons_comm u (fun j ↦ tildeFwdDiff δ j.succ (a j.succ))
    (fun j ↦ tildeFwdDiff δ j (Fin.tail a j)) (fun j h z ↦ by
      simp only [Fin.tail]; match a j.succ with
      | 0 | _ + 4 => rfl
      | 1 =>
        rw [tildeFwdDiff_one, tildeFwdDiff_one]
        have h1 : stepFwdDiff δ j.succ h (Fin.cons u z) =
            stepFwdDiff δ j (fun w ↦ h (Fin.cons u w)) z := by
          simpa using iterate_stepFwdDiff_cons δ j 1 u h z
        rw [h1, iterate_stepFwdDiff_cons δ j 2 u h z, iterate_stepFwdDiff_cons δ j 3 u h z]
      | 2 =>
        rw [tildeFwdDiff_two, tildeFwdDiff_two, iterate_stepFwdDiff_cons, iterate_stepFwdDiff_cons]
      | 3 => exact iterate_stepFwdDiff_cons δ j 3 u h z)
    (tildeFwdDiff δ 0 (a 0) f) y

private lemma tensorPolyDeriv_zero_eq_multiTildeFwdDiff {d : ℕ} (δ : ℝ) (a : Fin d → ℕ)
    (ha : ∀ j, a j ≤ 3) (f : (Fin d → ℝ) → ℝ) (k : Fin d → ℤ) :
    ∑ r : Fin d → Fin 5,
      (∏ j : Fin d, (Polynomial.derivative^[a j] (diffBasisPoly (r j))).eval 0) *
        multiFwdDiff δ (fun j ↦ (r j : ℕ)) f (gridPoint δ k) =
      multiTildeFwdDiff δ a f (gridPoint δ k) := by
  induction d with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin 0 → Fin 5)) = {0} := by ext g; simp [funext_iff]
    rw [huniv, Finset.sum_singleton,
      show (fun j : Fin 0 ↦ ((0 : Fin 0 → Fin 5) j : ℕ)) = 0 from funext fun j ↦ Fin.elim0 j,
      show a = 0 from funext fun j ↦ Fin.elim0 j, multiFwdDiff_zero, multiTildeFwdDiff_zero]; simp
  | succ d ih =>
    have hgp : gridPoint δ k = Fin.cons (δ * (k 0 : ℝ)) (gridPoint δ (Fin.tail k)) := by
      ext l; refine Fin.cases ?_ (fun j ↦ ?_) l <;> simp [Fin.tail]
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (d + 1) ↦ Fin 5)
      (fun p ↦ (Polynomial.derivative^[a 0] (diffBasisPoly p.1)).eval 0 *
        ((∏ j : Fin d, (Polynomial.derivative^[Fin.tail a j] (diffBasisPoly (p.2 j))).eval 0) *
          multiFwdDiff δ (fun j ↦ (p.2 j : ℕ))
            (fun z ↦ (stepFwdDiff δ 0)^[(p.1 : ℕ)] f (Fin.cons (δ * (k 0 : ℝ)) z))
            (gridPoint δ (Fin.tail k)))) _ fun p ↦ by
        rw [Fin.prod_univ_succ, mul_assoc, hgp, multiFwdDiff_cons]; congr 2]
    rw [Fintype.sum_prod_type]
    have hpush : ∀ r₀ : Fin 5,
        ∑ r' : Fin d → Fin 5, (Polynomial.derivative^[a 0] (diffBasisPoly r₀)).eval 0 *
          ((∏ j : Fin d, (Polynomial.derivative^[Fin.tail a j] (diffBasisPoly (r' j))).eval 0) *
            multiFwdDiff δ (fun j ↦ (r' j : ℕ))
              (fun z ↦ (stepFwdDiff δ 0)^[(r₀ : ℕ)] f (Fin.cons (δ * (k 0 : ℝ)) z))
              (gridPoint δ (Fin.tail k))) =
        (Polynomial.derivative^[a 0] (diffBasisPoly r₀)).eval 0 *
          multiTildeFwdDiff δ (Fin.tail a)
            (fun z ↦ (stepFwdDiff δ 0)^[(r₀ : ℕ)] f (Fin.cons (δ * (k 0 : ℝ)) z))
            (gridPoint δ (Fin.tail k)) := fun r₀ ↦ by
      rw [← Finset.mul_sum, ih (Fin.tail a) (fun j ↦ ha j.succ)]
    simp_rw [hpush, Fin.sum_univ_five]; rw [hgp, multiTildeFwdDiff_cons]
    have ha0 := ha 0
    interval_cases h0 : a 0
    · simp_rw [eval_deriv_diffBasisPoly_zero 0 (by omega)]
      simp
    · simp_rw [eval_deriv_diffBasisPoly_zero 1 (by omega)]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).1 = 3 from rfl,
        show (4 : Fin 5).1 = 4 from rfl, zero_mul, one_mul, zero_add, add_zero, tildeFwdDiff_one,
        Function.iterate_one, multiTildeFwdDiff_fun_add, multiTildeFwdDiff_fun_sub,
        multiTildeFwdDiff_const_mul]
      ring
    · simp_rw [eval_deriv_diffBasisPoly_zero 2 (by omega)]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).1 = 3 from rfl,
        show (4 : Fin 5).1 = 4 from rfl, zero_mul, one_mul, zero_add, add_zero, tildeFwdDiff_two,
        multiTildeFwdDiff_fun_sub]
      ring
    · simp_rw [eval_deriv_diffBasisPoly_zero 3 (by omega)]
      simp [tildeFwdDiff_three]

/-- Exact grid-point derivative formula: at every lattice point $\delta \bm{k}$ and for every
multi-index with $a_j \le 3$,
$D^{\bm{a}} Af(\delta \bm{k}) =
\delta^{-|\bm{a}|_1} \widetilde{\Delta}^{\bm{a}} f(\delta \bm{k})$. -/
theorem multiPartDeriv_interpOp_gridPoint {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (f : (Fin d → ℝ) → ℝ) {a : Fin d → ℕ} (ha : ∀ j, a j ≤ 3) (k : Fin d → ℤ) :
    multiPartDeriv a (interpOp δ f) (gridPoint δ k) =
      δ⁻¹ ^ multiIdxOrder a * multiTildeFwdDiff δ a f (gridPoint δ k) := by
  rw [multiPartDeriv_interpOp_eq_sum_of_le_three hδ f ha, gridFloor_gridPoint hδ]
  have hzero : ∀ j : Fin d, (gridPoint δ k j - δ * (k j : ℝ)) / δ = 0 := fun j ↦ by
    simp [gridPoint_apply]
  calc ∑ idx : Fin d → Fin 5,
        (∏ j : Fin d, (deriv^[a j] (interpWeight δ (k j) (idx j))) (gridPoint δ k j)) *
          f (gridPoint δ (k + fun j ↦ (idx j : ℤ)))
      = δ⁻¹ ^ multiIdxOrder a * ∑ idx : Fin d → Fin 5,
          (∏ j : Fin d, (Polynomial.derivative^[a j] (interpBasisPoly (idx j))).eval 0) *
            f (gridPoint δ (k + fun j ↦ (idx j : ℤ))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
        simp_rw [iteratedDeriv_interpWeight, hzero, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, ← multiIdxOrder_def]
        rw [mul_assoc]
    _ = δ⁻¹ ^ multiIdxOrder a * multiTildeFwdDiff δ a f (gridPoint δ k) := by
        congr 1
        exact (tensorPolyDeriv_eq_sum_multiFwdDiff δ a f k 0).trans
          (tensorPolyDeriv_zero_eq_multiTildeFwdDiff δ a ha f k)

/-- Exact floor-point derivative formula for every multi-index $|\bm{a}|_1 \le 3$ and every
$\bm{x} \in \mathbb{R}^d$:
$D^{\bm{a}} Af(\delta \bm{k}(\bm{x})) =
\delta^{-|\bm{a}|_1} \widetilde{\Delta}^{\bm{a}} f(\delta \bm{k}(\bm{x}))$. -/
theorem multiPartDeriv_interpOp_gridFloor {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (f : (Fin d → ℝ) → ℝ) {a : Fin d → ℕ} (ha : multiIdxOrder a ≤ 3) (x : Fin d → ℝ) :
    multiPartDeriv a (interpOp δ f) (gridPoint δ (gridFloor δ x)) =
      δ⁻¹ ^ multiIdxOrder a * multiTildeFwdDiff δ a f (gridPoint δ (gridFloor δ x)) :=
  multiPartDeriv_interpOp_gridPoint hδ f (fun j ↦ (apply_le_multiIdxOrder a j).trans ha)
    (gridFloor δ x)

end Papers.arxiv_2312_10831
