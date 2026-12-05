module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Cossu, "Some applications of a new
   approach to factorization", arXiv:2312.08145, https://arxiv.org/abs/2312.08145. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08145.AbstractPremonoids
public import PaperLib.RingTheory.OreLocalization.UniformDimAdditivity
public import PaperLib.GroupTheory.Semigroup.WeakIdealSystem
public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Defs
public import Mathlib.RingTheory.Ideal.IsPrimary
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Noetherian.Basic


/-!
# Classical Applications of Abstract Factorization

Formalizes Section 3 (*A review of the known applications*) of Laura Cossu,
*Some applications of a new approach to factorization* (`arXiv:2312.08145`), deriving classical
factorization theorems as corollaries of `artinian_premonoid_isFactorable` (`Theorem 2.2`):

1. **Section 3.1 (`sub: classical`)**:
   - `accp_of_isUnitCancellative_of_accpl_accpr`: unit-cancellativity together with `ACCPL` and
     `ACCPR` implies `ACCP` (`(Premonoid.div H).IsArtinian`).
   - `unitCancellative_accpl_accpr_atomic` (Corollary 3.1): every non-unit in a unit-cancellative
     monoid satisfying `ACCPL` and `ACCPR` is a nonempty product of classical atoms.
   - `dedekindFinite_accp_factorable` (Corollary 3.2): every non-unit in a Dedekind-finite monoid
     satisfying `ACCP` is a nonempty product of classical irreducibles.
2. **Section 3.2 (`corollary cat`)**:
   - `corollary_cat_finite_uniformDim_direct_sum` (Corollary 3.3): every left module of finite
     uniform dimension over a ring $R$ decomposes as a finite direct sum (both external and
     internal) of indecomposable $R$-modules.
3. **Section 3.3 (`Lasker-Noether` and `Hal-Ko98`)**:
   - `lasker_noether_primary_decomposition` (Corollary 3.4, Lasker–Noether theorem): every proper
     ideal in a Noetherian commutative ring is a finite nonempty intersection of primary ideals.
   - `halter_koch_r_noetherian_irreducible_decomposition` (Corollary 3.5): every proper $r$-ideal
     in an $r$-Noetherian commutative monoid is a finite nonempty intersection of irreducible
     $r$-ideals.
4. **Section 3.4 (Power monoids)**:
   - `reducedPowerMonoid_dedekindFinite_and_factorable` (Proposition 3.6): for any monoid $M$, the
     reduced power monoid $\mathcal{P}_{\mathrm{fin},1}(M)$ is Dedekind-finite with trivial unit
     group $\{\{1_M\}\}$, has Artinian divisibility premonoid, and every non-identity element
     factors into classical irreducibles.
-/

public section

namespace Papers.arxiv_2312_08145

open Semigroup
open scoped DirectSum

/-! ### 0. Shared Order and Divisibility Helpers -/

private lemma wellFounded_of_no_descending_seq {α : Type*} {r : α → α → Prop}
    (hno : ¬ ∃ f : ℕ → α, ∀ n : ℕ, r (f (n + 1)) (f n)) : WellFounded r := by
  classical
  refine ⟨fun x => ?_⟩
  by_contra hnot
  have hstep : ∀ y : α, ¬ Acc r y → ∃ z : α, r z y ∧ ¬ Acc r z := by
    intro y hy
    by_contra hall
    push Not at hall
    exact hy ⟨y, fun z hzy => hall z hzy⟩
  let seq : ℕ → {y : α // ¬ Acc r y} :=
    Nat.rec ⟨x, hnot⟩ fun _ ih =>
      let h := hstep ih.1 ih.2
      ⟨Classical.choose h, (Classical.choose_spec h).2⟩
  refine hno ⟨fun n => (seq n).1, fun n => ?_⟩
  exact (Classical.choose_spec (hstep (seq n).1 (seq n).2)).1

private lemma no_descending_seq_of_wellFounded {α : Type*} {r : α → α → Prop}
    (hwf : WellFounded r) : ¬ ∃ f : ℕ → α, ∀ n : ℕ, r (f (n + 1)) (f n) := by
  rintro ⟨f, hf⟩
  have hacc : ∀ x : α, Acc r x → ∀ n : ℕ, f n = x → False := by
    intro x hx
    induction hx with
    | intro y _ ih =>
      intro n hfn
      exact ih (f (n + 1)) (hfn ▸ hf n) (n + 1) rfl
  exact hacc (f 0) (hwf.apply (f 0)) 0 rfl

private lemma stabilizes_of_wellFounded_preorder {α : Type*} (le : α → α → Prop)
    (hle_refl : ∀ x, le x x) (hle_trans : ∀ {x y z}, le x y → le y z → le x z)
    (hwf : WellFounded (fun b c : α => le b c ∧ ¬ le c b))
    (f : ℕ → α) (hchain : ∀ n : ℕ, le (f (n + 1)) (f n)) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → le (f k) (f (k + 1)) := by
  classical
  have hmono : ∀ a b : ℕ, a ≤ b → le (f b) (f a) := by
    intro a b hab
    induction hab with
    | refl => exact hle_refl (f a)
    | @step c _ ih => exact hle_trans (hchain c) ih
  by_contra hno
  push Not at hno
  let idx : ℕ → ℕ :=
    Nat.rec (Classical.choose (hno 0)) fun _ prev => Classical.choose (hno (prev + 1))
  have hidx_step : ∀ m : ℕ, idx m + 1 ≤ idx (m + 1) := fun m =>
    (Classical.choose_spec (hno (idx m + 1))).1
  have hidx_nle : ∀ m : ℕ, ¬ le (f (idx m)) (f (idx m + 1)) := by
    intro m
    cases m with
    | zero => exact (Classical.choose_spec (hno 0)).2
    | succ m => exact (Classical.choose_spec (hno (idx m + 1))).2
  refine no_descending_seq_of_wellFounded hwf ⟨fun m => f (idx m), fun m => ?_⟩
  refine ⟨hmono (idx m) (idx (m + 1)) (Nat.le_of_succ_le (hidx_step m)), fun hback => ?_⟩
  exact hidx_nle m (hle_trans hback (hmono (idx m + 1) (idx (m + 1)) (hidx_step m)))

private lemma isDedekindFinite_of_unitCancellative {H : Type*} [Monoid H]
    (huc : ∀ x y : H, (x * y = x → IsUnit y) ∧ (y * x = x → IsUnit y)) :
    IsDedekindFiniteMonoid H where
  mul_eq_one_symm {x y} hxy := by
    rcases (huc x (y * x)).1 (by rw [← mul_assoc, hxy, one_mul]) with ⟨u, hu⟩
    have hidem : (y * x) * (y * x) = y * x := by
      calc (y * x) * (y * x) = y * (x * y) * x := by simp [mul_assoc]
        _ = y * x := by rw [hxy, mul_one]
    calc y * x = (y * x) * ((u : H) * (u⁻¹ : Hˣ)) := by simp
      _ = ((y * x) * (y * x)) * (u⁻¹ : Hˣ) := by rw [hu, ← mul_assoc]
      _ = (u : H) * (u⁻¹ : Hˣ) := by rw [hidem, ← hu]
      _ = 1 := Units.mul_inv u

private lemma isUnit_of_isUnit_mul_left_of_dedekind {H : Type*} [Monoid H]
    [IsDedekindFiniteMonoid H] {x y : H} (h : IsUnit (x * y)) : IsUnit y := by
  rcases h with ⟨u, hu⟩
  have h1 : (x * y) * (u⁻¹ : Hˣ) = 1 := by rw [← hu, Units.mul_inv]
  have h2 : (y * (u⁻¹ : Hˣ)) * x = 1 :=
    IsDedekindFiniteMonoid.mul_eq_one_symm (by simpa [mul_assoc] using h1)
  have h3 : ((u⁻¹ : Hˣ) * x) * y = 1 :=
    IsDedekindFiniteMonoid.mul_eq_one_symm (by simpa [mul_assoc] using h2)
  exact ⟨⟨y, (u⁻¹ : Hˣ) * x, by simpa [mul_assoc] using h2, h3⟩, rfl⟩

private lemma isUnit_of_isUnit_mul_right_of_dedekind {H : Type*} [Monoid H]
    [IsDedekindFiniteMonoid H] {x y : H} (h : IsUnit (x * y)) : IsUnit x := by
  rcases h with ⟨u, hu⟩
  have h1 : (x * y) * (u⁻¹ : Hˣ) = 1 := by rw [← hu, Units.mul_inv]
  have h2 : (y * (u⁻¹ : Hˣ)) * x = 1 :=
    IsDedekindFiniteMonoid.mul_eq_one_symm (by simpa [mul_assoc] using h1)
  exact ⟨⟨x, y * (u⁻¹ : Hˣ), by simpa [mul_assoc] using h1, h2⟩, rfl⟩

/-! ### 1. Section 3.1: Classical Atomicity and Factorability Theorems -/

/-- Any unit-cancellative monoid satisfying both `ACCPL` and `ACCPR` satisfies `ACCP`
(Tringali 2020, Corollary 4.6). -/
theorem accp_of_isUnitCancellative_of_accpl_accpr {H : Type*} [Monoid H]
    (huc : ∀ x y : H, (x * y = x → IsUnit y) ∧ (y * x = x → IsUnit y))
    (haccpl : WellFounded (fun b c : H => (∃ u : H, c = u * b) ∧ ¬ ∃ u : H, b = u * c))
    (haccpr : WellFounded (fun b c : H => (∃ v : H, c = b * v) ∧ ¬ ∃ v : H, b = c * v)) :
    (Premonoid.div H).IsArtinian := by
  classical
  have hdf : IsDedekindFiniteMonoid H := isDedekindFinite_of_unitCancellative huc
  rw [Premonoid.div_isArtinian_iff_accp]
  refine wellFounded_of_no_descending_seq ?_
  rintro ⟨x, hx⟩
  have hstep : ∀ k : ℕ, ∃ u v : H, x k = u * x (k + 1) * v := fun k => (hx k).1
  let u : ℕ → H := fun k => Classical.choose (hstep k)
  let v : ℕ → H := fun k => Classical.choose (Classical.choose_spec (hstep k))
  have huv : ∀ k : ℕ, x k = u k * x (k + 1) * v k := fun k =>
    Classical.choose_spec (Classical.choose_spec (hstep k))
  let leftPrefix : ℕ → H := Nat.rec (1 : H) (fun k prev => prev * u k)
  let y : ℕ → H := fun k => leftPrefix k * x k
  have hy_rel : ∀ k : ℕ, y (k + 1) * v k = y k := by
    intro k
    calc y (k + 1) * v k
        = (leftPrefix k * u k) * x (k + 1) * v k := rfl
      _ = leftPrefix k * (u k * x (k + 1) * v k) := by simp [mul_assoc]
      _ = leftPrefix k * x k := by rw [← huv k]
      _ = y k := rfl
  obtain ⟨N, hstabR⟩ := stabilizes_of_wellFounded_preorder
    (fun b c : H => ∃ w : H, c = b * w)
    (fun b => ⟨1, (mul_one b).symm⟩)
    (fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => ⟨w₁ * w₂, by rw [h₂, h₁, mul_assoc]⟩)
    haccpr y (fun k => ⟨v k, (hy_rel k).symm⟩)
  have hv_unit : ∀ m : ℕ, IsUnit (v (N + m)) := by
    intro m
    rcases hstabR (N + m) (Nat.le_add_right N m) with ⟨w, hw⟩
    have hfix : y (N + m) * (w * v (N + m)) = y (N + m) := by
      rw [← mul_assoc, ← hw, hy_rel]
    exact isUnit_of_isUnit_mul_left_of_dedekind ((huc (y (N + m)) (w * v (N + m))).1 hfix)
  let ε : ℕ → Hˣ := fun m => Classical.choose (hv_unit m)
  have hε : ∀ m : ℕ, (ε m : H) = v (N + m) := fun m => Classical.choose_spec (hv_unit m)
  let rightUnit : ℕ → Hˣ := Nat.rec (1 : Hˣ) (fun m prev => ε m * prev)
  let z : ℕ → H := fun m => x (N + m) * Units.val (rightUnit m)
  have hz_rel : ∀ m : ℕ, u (N + m) * z (m + 1) = z m := by
    intro m
    calc u (N + m) * z (m + 1)
        = u (N + m) * (x (N + m + 1) * ((ε m : H) * Units.val (rightUnit m))) := rfl
      _ = (u (N + m) * x (N + m + 1) * v (N + m)) * Units.val (rightUnit m) := by
          rw [hε m]; simp [mul_assoc]
      _ = x (N + m) * Units.val (rightUnit m) := by rw [← huv (N + m)]
      _ = z m := rfl
  obtain ⟨M, hstabL⟩ := stabilizes_of_wellFounded_preorder
    (fun b c : H => ∃ t : H, c = t * b)
    (fun b => ⟨1, (one_mul b).symm⟩)
    (fun ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ => ⟨t₂ * t₁, by rw [h₂, h₁, mul_assoc]⟩)
    haccpl z (fun m => ⟨u (N + m), (hz_rel m).symm⟩)
  rcases hstabL M (le_refl M) with ⟨t, ht⟩
  have hcancel : x (N + M + 1) * (ε M : H) = t * x (N + M) := by
    have h1 : (x (N + M + 1) * (ε M : H)) * Units.val (rightUnit M) =
        (t * x (N + M)) * Units.val (rightUnit M) := by
      calc (x (N + M + 1) * (ε M : H)) * Units.val (rightUnit M)
          = x (N + M + 1) * ((ε M : H) * Units.val (rightUnit M)) := by simp [mul_assoc]
        _ = z (M + 1) := rfl
        _ = t * z M := ht
        _ = (t * x (N + M)) * Units.val (rightUnit M) := by simp [z, mul_assoc]
    calc x (N + M + 1) * (ε M : H)
        = ((x (N + M + 1) * (ε M : H)) * Units.val (rightUnit M)) *
            Units.val ((rightUnit M)⁻¹) := by simp [mul_assoc]
      _ = ((t * x (N + M)) * Units.val (rightUnit M)) *
            Units.val ((rightUnit M)⁻¹) := by rw [h1]
      _ = t * x (N + M) := by simp [mul_assoc]
  refine (hx (N + M)).2 ⟨t, Units.val ((ε M)⁻¹), ?_⟩
  calc x (N + M + 1)
      = (x (N + M + 1) * (ε M : H)) * Units.val ((ε M)⁻¹) := by simp [mul_assoc]
    _ = t * x (N + M) * Units.val ((ε M)⁻¹) := by rw [hcancel]

/-- In a unit-cancellative monoid satisfying `ACCPL` and `ACCPR`, every `div`-irreducible
element is a classical atom. -/
theorem div_isAtom_of_isIrreducible_of_unitCancellative_accpl_accpr {H : Type*} [Monoid H]
    (huc : ∀ x y : H, (x * y = x → IsUnit y) ∧ (y * x = x → IsUnit y))
    (haccpl : WellFounded (fun b c : H => (∃ u : H, c = u * b) ∧ ¬ ∃ u : H, b = u * c))
    (haccpr : WellFounded (fun b c : H => (∃ v : H, c = b * v) ∧ ¬ ∃ v : H, b = c * v))
    {a : H} (hirr : (Premonoid.div H).IsIrreducible a) : IsClassicalAtom a := by
  have hdf : IsDedekindFiniteMonoid H := isDedekindFinite_of_unitCancellative huc
  rw [← div_isAtom_iff_isClassicalAtom, Premonoid.isAtom_iff,
    div_isUnit_iff_of_isDedekindFinite]
  rw [Premonoid.div_isIrreducible_iff_of_isDedekindFinite] at hirr
  refine ⟨hirr.1, fun x y hx hy hxy => ?_⟩
  rw [div_isUnit_iff_of_isDedekindFinite] at hx hy
  rcases hirr.2 x y hxy hx hy with ⟨u, v, hxuav⟩ | ⟨u, v, hyuav⟩
  · have ha_eq : u * a * (v * y) = a := by
      calc u * a * (v * y) = (u * a * v) * y := by simp [mul_assoc]
        _ = x * y := by rw [← hxuav]
        _ = a := hxy
    let f : ℕ → H := Nat.rec a (fun _ prev => u * prev)
    have hf_step : ∀ k : ℕ, f (k + 1) * (v * y) = f k := by
      intro k
      induction k with
      | zero => exact ha_eq
      | succ k ih =>
        calc f (k + 2) * (v * y) = u * (f (k + 1) * (v * y)) := by simp [f, mul_assoc]
          _ = u * f k := by rw [ih]
          _ = f (k + 1) := rfl
    obtain ⟨N, hstab⟩ := stabilizes_of_wellFounded_preorder
      (fun b c : H => ∃ w : H, c = b * w)
      (fun b => ⟨1, (mul_one b).symm⟩)
      (fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => ⟨w₁ * w₂, by rw [h₂, h₁, mul_assoc]⟩)
      haccpr f (fun k => ⟨v * y, (hf_step k).symm⟩)
    rcases hstab N (le_refl N) with ⟨w, hw⟩
    have hfix : f N * (w * (v * y)) = f N := by
      rw [← mul_assoc, ← hw, hf_step N]
    have hunit_vy : IsUnit (v * y) :=
      isUnit_of_isUnit_mul_left_of_dedekind ((huc (f N) (w * (v * y))).1 hfix)
    exact hy (isUnit_of_isUnit_mul_left_of_dedekind hunit_vy)
  · have ha_eq : (x * u) * a * v = a := by
      calc (x * u) * a * v = x * (u * a * v) := by simp [mul_assoc]
        _ = x * y := by rw [← hyuav]
        _ = a := hxy
    let g : ℕ → H := Nat.rec a (fun _ prev => prev * v)
    have hg_step : ∀ k : ℕ, (x * u) * g (k + 1) = g k := by
      intro k
      induction k with
      | zero => simpa [g, mul_assoc] using ha_eq
      | succ k ih =>
        calc (x * u) * g (k + 2) = ((x * u) * g (k + 1)) * v := by simp [g, mul_assoc]
          _ = g k * v := by rw [ih]
          _ = g (k + 1) := rfl
    obtain ⟨N, hstab⟩ := stabilizes_of_wellFounded_preorder
      (fun b c : H => ∃ t : H, c = t * b)
      (fun b => ⟨1, (one_mul b).symm⟩)
      (fun ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ => ⟨t₂ * t₁, by rw [h₂, h₁, mul_assoc]⟩)
      haccpl g (fun k => ⟨x * u, (hg_step k).symm⟩)
    rcases hstab N (le_refl N) with ⟨t, ht⟩
    have hfix : ((x * u) * t) * g N = g N := by
      calc ((x * u) * t) * g N = (x * u) * (t * g N) := by simp [mul_assoc]
        _ = (x * u) * g (N + 1) := by rw [← ht]
        _ = g N := hg_step N
    have hunit_xu : IsUnit (x * u) :=
      isUnit_of_isUnit_mul_right_of_dedekind ((huc (g N) ((x * u) * t)).2 hfix)
    exact hx (isUnit_of_isUnit_mul_right_of_dedekind hunit_xu)

/-- **Corollary 3.1** (Cohn 2006, Proposition 0.9.3; Tringali 2020): every non-unit in a
unit-cancellative monoid satisfying `ACCPL` and `ACCPR` is a nonempty product of classical atoms. -/
theorem unitCancellative_accpl_accpr_atomic {H : Type*} [Monoid H]
    (huc : ∀ x y : H, (x * y = x → IsUnit y) ∧ (y * x = x → IsUnit y))
    (haccpl : WellFounded (fun b c : H => (∃ u : H, c = u * b) ∧ ¬ ∃ u : H, b = u * c))
    (haccpr : WellFounded (fun b c : H => (∃ v : H, c = b * v) ∧ ¬ ∃ v : H, b = c * v))
    {a : H} (ha : ¬ IsUnit a) :
    ∃ l : List H, l ≠ [] ∧ (∀ x ∈ l, IsClassicalAtom x) ∧ l.prod = a := by
  have hdf : IsDedekindFiniteMonoid H := isDedekindFinite_of_unitCancellative huc
  have haccp : (Premonoid.div H).IsArtinian :=
    accp_of_isUnitCancellative_of_accpl_accpr huc haccpl haccpr
  have ha_div : ¬ (Premonoid.div H).IsUnit a :=
    mt div_isUnit_iff_of_isDedekindFinite.mp ha
  rcases haccp.exists_prod_isIrreducibleOfDegree (le_refl 2) ha_div with
    ⟨l, hl_ne, hl_irr, hl_prod⟩
  exact ⟨l, hl_ne, fun x hx =>
    div_isAtom_of_isIrreducible_of_unitCancellative_accpl_accpr huc haccpl haccpr (hl_irr x hx),
    hl_prod⟩

/-- **Corollary 3.2** (Anderson–Valdes-Leon 1996, Theorem 3.2; Tringali 2020, Corollary 4.1):
every non-unit in a Dedekind-finite monoid satisfying `ACCP` is a nonempty product of classical
irreducibles. -/
theorem dedekindFinite_accp_factorable {H : Type*} [Monoid H] [IsDedekindFiniteMonoid H]
    (haccp : (Premonoid.div H).IsArtinian) {a : H} (ha : ¬ IsUnit a) :
    ∃ l : List H, l ≠ [] ∧ (∀ x ∈ l, IsClassicalIrreducible x) ∧ l.prod = a := by
  have ha_div : ¬ (Premonoid.div H).IsUnit a :=
    mt div_isUnit_iff_of_isDedekindFinite.mp ha
  rcases haccp.exists_prod_isIrreducibleOfDegree (le_refl 2) ha_div with
    ⟨l, hl_ne, hl_irr, hl_prod⟩
  exact ⟨l, hl_ne, fun x hx => div_isIrreducible_iff_isClassicalIrreducible.mp (hl_irr x hx),
    hl_prod⟩

/-! ### 2. Section 3.2: Direct-Sum Decompositions of Modules of Finite Uniform Dimension -/

/-- A left `R`-module `M` is *indecomposable* if it is nontrivial and cannot be written as an
internal direct sum of two nontrivial submodules. -/
def IsIndecomposableModule (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧ ∀ A B : Submodule R M, IsCompl A B → A = ⊥ ∨ B = ⊥

private lemma isIndecomposableModule_of_linearEquiv {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (hM : IsIndecomposableModule R M) : IsIndecomposableModule R N := by
  have hnt : Nontrivial N := by
    rcases hM.1 with ⟨x, y, hxy⟩
    exact ⟨⟨e x, e y, fun h => hxy (e.injective h)⟩⟩
  refine ⟨hnt, fun A B hAB => ?_⟩
  have hmapA : (A.comap e.toLinearMap).map e.toLinearMap = A :=
    Submodule.map_comap_eq_of_surjective e.surjective A
  have hmapB : (B.comap e.toLinearMap).map e.toLinearMap = B :=
    Submodule.map_comap_eq_of_surjective e.surjective B
  have hcompl_pre : IsCompl ((Submodule.orderIsoMapComap e) (A.comap e.toLinearMap))
      ((Submodule.orderIsoMapComap e) (B.comap e.toLinearMap)) := by
    change IsCompl ((A.comap e.toLinearMap).map e.toLinearMap)
      ((B.comap e.toLinearMap).map e.toLinearMap)
    rwa [hmapA, hmapB]
  have hcomap := ((Submodule.orderIsoMapComap e).isCompl_iff).mpr hcompl_pre
  rcases hM.2 _ _ hcomap with hA | hB
  · left
    ext x
    simp only [Submodule.mem_bot]
    refine ⟨fun hx => ?_, fun hx => hx ▸ A.zero_mem⟩
    have hx' : e.symm x ∈ A.comap e.toLinearMap := by simpa using hx
    rw [hA, Submodule.mem_bot] at hx'
    simpa using congrArg e hx'
  · right
    ext x
    simp only [Submodule.mem_bot]
    refine ⟨fun hx => ?_, fun hx => hx ▸ B.zero_mem⟩
    have hx' : e.symm x ∈ B.comap e.toLinearMap := by simpa using hx
    rw [hB, Submodule.mem_bot] at hx'
    simpa using congrArg e hx'

/-- Bundled left `R`-module of finite Goldie uniform dimension in universe `u`. -/
structure FiniteUniformDimMod.{u_R, u} (R : Type u_R) [Ring R] : Type (max u_R (u + 1)) where
  /-- The underlying additive commutative group. -/
  carrier : Type u
  /-- Additive commutative group structure on `carrier`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- Left `R`-module structure on `carrier`. -/
  [module : Module R carrier]
  /-- Finite Goldie uniform dimension hypothesis. -/
  [finiteGoldieDim : Module.HasFiniteGoldieDim R carrier]

attribute [local instance] FiniteUniformDimMod.addCommGroup FiniteUniformDimMod.module
  FiniteUniformDimMod.finiteGoldieDim

/-- Setoid identifying finite-uniform-dimension `R`-modules that are `R`-linearly isomorphic. -/
@[expose]
def finiteUniformDimModSetoid.{u_R, u} (R : Type u_R) [Ring R] :
    Setoid (FiniteUniformDimMod.{u_R, u} R) where
  r A B := Nonempty (A.carrier ≃ₗ[R] B.carrier)
  iseqv :=
    { refl := fun A => ⟨LinearEquiv.refl R A.carrier⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ }

instance instSetoidFiniteUniformDimMod.{u_R, u} (R : Type u_R) [Ring R] :
    Setoid (FiniteUniformDimMod.{u_R, u} R) :=
  finiteUniformDimModSetoid R

/-- Isomorphism classes of left `R`-modules of finite uniform dimension, forming a commutative
monoid under direct sum `[M] ⊕ [N] := [M × N]` with identity `[0]`. -/
abbrev FiniteUniformDimIsoClass.{u_R, u} (R : Type u_R) [Ring R] : Type (max u_R (u + 1)) :=
  Quotient (instSetoidFiniteUniformDimMod.{u_R, u} R)

/-- Zero object in `FiniteUniformDimMod R`. -/
@[expose]
def zeroFiniteUniformDimMod.{u_R, u} (R : Type u_R) [Ring R] :
    FiniteUniformDimMod.{u_R, u} R where
  carrier := PUnit
  finiteGoldieDim := Module.hasFiniteGoldieDim_of_uniformDim_lt_top (by
    rw [Module.uniformDim_of_subsingleton]; exact (by decide : (0 : ℕ∞) < ⊤))

/-- Direct product object in `FiniteUniformDimMod R`. -/
@[expose]
def prodFiniteUniformDimMod.{u_R, u} {R : Type u_R} [Ring R]
    (A B : FiniteUniformDimMod.{u_R, u} R) : FiniteUniformDimMod.{u_R, u} R where
  carrier := A.carrier × B.carrier
  finiteGoldieDim :=
    (Module.HasFiniteGoldieDim.prod_iff R A.carrier B.carrier).mpr
      ⟨A.finiteGoldieDim, B.finiteGoldieDim⟩

private def linearEquivOfSubsingleton {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Subsingleton M] [Subsingleton N] : M ≃ₗ[R] N where
  toFun _ := 0
  map_add' _ _ := (add_zero 0).symm
  map_smul' _ _ := (smul_zero _).symm
  invFun _ := 0
  left_inv x := Subsingleton.elim _ x
  right_inv y := Subsingleton.elim _ y

instance instCommMonoidFiniteUniformDimIsoClass.{u_R, u} (R : Type u_R) [Ring R] :
    CommMonoid (FiniteUniformDimIsoClass.{u_R, u} R) where
  mul := Quotient.lift₂
    (fun A B => Quotient.mk (instSetoidFiniteUniformDimMod.{u_R, u} R)
      (prodFiniteUniformDimMod A B))
    (fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ => Quotient.sound ⟨e₁.prodCongr e₂⟩)
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun A B C =>
    Quotient.sound ⟨LinearEquiv.prodAssoc R A.carrier B.carrier C.carrier⟩
  one := Quotient.mk (instSetoidFiniteUniformDimMod.{u_R, u} R) (zeroFiniteUniformDimMod R)
  one_mul a := Quotient.inductionOn a fun A =>
    Quotient.sound ⟨LinearEquiv.uniqueProd (M := A.carrier) (M₂ := PUnit.{u + 1})⟩
  mul_one a := Quotient.inductionOn a fun A =>
    Quotient.sound ⟨LinearEquiv.prodUnique (M := A.carrier) (M₂ := PUnit.{u + 1})⟩
  mul_comm a b := Quotient.inductionOn₂ a b fun A B =>
    Quotient.sound ⟨LinearEquiv.prodComm R A.carrier B.carrier⟩

/-- The finite Goldie uniform dimension `dim_R(M) : ℕ` of an isomorphism class `[M]`. -/
noncomputable def uniformDimVal.{u_R, u} {R : Type u_R} [Ring R] :
    FiniteUniformDimIsoClass.{u_R, u} R → ℕ :=
  Quotient.lift
    (fun A => (Module.uniformDim R A.carrier).toNat)
    (fun _ _ ⟨e⟩ => congrArg ENat.toNat e.uniformDim_eq)

private lemma coe_uniformDimVal.{u_R, u} {R : Type u_R} [Ring R]
    (A : FiniteUniformDimMod.{u_R, u} R) :
    ((uniformDimVal (Quotient.mk (instSetoidFiniteUniformDimMod.{u_R, u} R) A) : ℕ) : ℕ∞) =
      Module.uniformDim R A.carrier :=
  ENat.natCast_toNat (ne_of_lt
    ((Module.hasFiniteGoldieDim_iff_uniformDim_lt_top R A.carrier).mp A.finiteGoldieDim))

private lemma uniformDimVal_one.{u_R, u} (R : Type u_R) [Ring R] :
    uniformDimVal (1 : FiniteUniformDimIsoClass.{u_R, u} R) = 0 := by
  change (Module.uniformDim R PUnit).toNat = 0
  rw [Module.uniformDim_of_subsingleton]; rfl

private lemma uniformDimVal_mul.{u_R, u} {R : Type u_R} [Ring R]
    (x y : FiniteUniformDimIsoClass.{u_R, u} R) :
    uniformDimVal (x * y) = uniformDimVal x + uniformDimVal y := by
  refine Quotient.inductionOn₂ x y fun A B => ?_
  apply Nat.cast_injective (R := ℕ∞)
  rw [Nat.cast_add]
  change ((uniformDimVal (Quotient.mk (instSetoidFiniteUniformDimMod.{u_R, u} R)
      (prodFiniteUniformDimMod A B)) : ℕ) : ℕ∞) =
    ((uniformDimVal (Quotient.mk (instSetoidFiniteUniformDimMod.{u_R, u} R) A) : ℕ) : ℕ∞) +
      ((uniformDimVal (Quotient.mk (instSetoidFiniteUniformDimMod.{u_R, u} R) B) : ℕ) : ℕ∞)
  rw [coe_uniformDimVal (prodFiniteUniformDimMod A B), coe_uniformDimVal A,
    coe_uniformDimVal B]
  exact Module.uniformDim_prod R A.carrier B.carrier

private lemma uniformDimVal_eq_zero_iff.{u_R, u} {R : Type u_R} [Ring R]
    (x : FiniteUniformDimIsoClass.{u_R, u} R) :
    uniformDimVal x = 0 ↔ x = 1 := by
  refine Quotient.inductionOn x fun A => ?_
  constructor
  · intro h0
    have hdim0 : Module.uniformDim R A.carrier = 0 := by
      rw [← coe_uniformDimVal A]; exact_mod_cast h0
    have hsub : Subsingleton A.carrier := (Module.uniformDim_eq_zero_iff R A.carrier).mp hdim0
    exact Quotient.sound ⟨linearEquivOfSubsingleton (N := PUnit.{u + 1})⟩
  · intro h1
    rw [h1]
    exact uniformDimVal_one R

/-- The premonoid structure on isomorphism classes of finite-uniform-dimension `R`-modules
ordered by `[M] ≤ [N] ↔ dim_R(M) ≤ dim_R(N)`. -/
noncomputable def uniformDimPremonoid.{u_R, u} (R : Type u_R) [Ring R] :
    Premonoid (FiniteUniformDimIsoClass.{u_R, u} R) where
  le x y := uniformDimVal x ≤ uniformDimVal y
  le_refl _ := le_rfl
  le_trans hxy hyz := le_trans hxy hyz

/-- `uniformDimPremonoid R` is Artinian because `dim_R` takes values in `ℕ`. -/
theorem uniformDimPremonoid_isArtinian.{u_R, u} (R : Type u_R) [Ring R] :
    (uniformDimPremonoid.{u_R, u} R).IsArtinian := by
  have hlt : ∀ x y : FiniteUniformDimIsoClass.{u_R, u} R,
      (uniformDimPremonoid.{u_R, u} R).lt x y ↔ uniformDimVal x < uniformDimVal y := by
    intro x y
    simp only [Premonoid.lt_iff, uniformDimPremonoid]
    omega
  exact Subrelation.wf (r := InvImage (· < ·) uniformDimVal)
    (fun hxy => (hlt _ _).mp hxy) (InvImage.wf uniformDimVal Nat.lt_wfRel.wf)

/-- Units of `uniformDimPremonoid R` are precisely `{1}` (the isomorphism class of `0`). -/
theorem uniformDimPremonoid_isUnit_iff.{u_R, u} {R : Type u_R} [Ring R]
    (x : FiniteUniformDimIsoClass.{u_R, u} R) :
    (uniformDimPremonoid.{u_R, u} R).IsUnit x ↔ x = 1 := by
  simp only [Premonoid.isUnit_iff, uniformDimPremonoid, uniformDimVal_one]
  rw [← uniformDimVal_eq_zero_iff]
  omega

private lemma submodule_nontrivial_of_ne_bot {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P : Submodule R M} (hP : P ≠ ⊥) : Nontrivial P := by
  rw [Submodule.ne_bot_iff] at hP
  rcases hP with ⟨x, hxP, hx0⟩
  exact ⟨⟨0, ⟨x, hxP⟩, fun h => hx0 (congrArg Subtype.val h).symm⟩⟩

/-- Irreducible elements of `uniformDimPremonoid R` are precisely the isomorphism classes of
indecomposable `R`-modules of finite uniform dimension. -/
theorem uniformDimPremonoid_isIrreducible_iff.{u_R, u} {R : Type u_R} [Ring R]
    (A : FiniteUniformDimMod.{u_R, u} R) :
    (uniformDimPremonoid.{u_R, u} R).IsIrreducible
        (Quotient.mk (instSetoidFiniteUniformDimMod.{u_R, u} R) A) ↔
      IsIndecomposableModule R A.carrier := by
  rw [Premonoid.isIrreducible_iff, uniformDimPremonoid_isUnit_iff, ← uniformDimVal_eq_zero_iff]
  constructor
  · rintro ⟨hx0, hirr⟩
    have hdim_pos : 1 ≤ Module.uniformDim R A.carrier := by
      rw [← coe_uniformDimVal A]
      exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hx0)
    refine ⟨(Module.one_le_uniformDim_iff_nontrivial R A.carrier).mp hdim_pos, fun P Q hPQ => ?_⟩
    by_contra hneither
    push Not at hneither
    have hP_nt : Nontrivial P := submodule_nontrivial_of_ne_bot hneither.1
    have hQ_nt : Nontrivial Q := submodule_nontrivial_of_ne_bot hneither.2
    let mP : FiniteUniformDimMod.{u_R, u} R :=
      { carrier := P, finiteGoldieDim := Submodule.hasFiniteGoldieDim A.finiteGoldieDim P }
    let mQ : FiniteUniformDimMod.{u_R, u} R :=
      { carrier := Q, finiteGoldieDim := Submodule.hasFiniteGoldieDim A.finiteGoldieDim Q }
    let y : FiniteUniformDimIsoClass.{u_R, u} R :=
      Quotient.mk (instSetoidFiniteUniformDimMod.{u_R, u} R) mP
    let z : FiniteUniformDimIsoClass.{u_R, u} R :=
      Quotient.mk (instSetoidFiniteUniformDimMod.{u_R, u} R) mQ
    have hy_pos : 0 < uniformDimVal y := by
      apply Nat.cast_lt (α := ℕ∞).mp
      rw [coe_uniformDimVal mP, Nat.cast_zero]
      exact lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1)
        ((Module.one_le_uniformDim_iff_nontrivial R P).mpr hP_nt)
    have hz_pos : 0 < uniformDimVal z := by
      apply Nat.cast_lt (α := ℕ∞).mp
      rw [coe_uniformDimVal mQ, Nat.cast_zero]
      exact lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1)
        ((Module.one_le_uniformDim_iff_nontrivial R Q).mpr hQ_nt)
    have hyz : y * z = Quotient.mk (instSetoidFiniteUniformDimMod.{u_R, u} R) A :=
      Quotient.sound ⟨Submodule.prodEquivOfIsCompl P Q hPQ⟩
    have hsum : uniformDimVal y + uniformDimVal z =
        uniformDimVal (Quotient.mk (instSetoidFiniteUniformDimMod.{u_R, u} R) A) := by
      rw [← uniformDimVal_mul, hyz]
    have hlty : (uniformDimPremonoid R).lt y
        (Quotient.mk (instSetoidFiniteUniformDimMod.{u_R, u} R) A) := by
      simp only [Premonoid.lt_iff, uniformDimPremonoid]
      omega
    have hltz : (uniformDimPremonoid R).lt z
        (Quotient.mk (instSetoidFiniteUniformDimMod.{u_R, u} R) A) := by
      simp only [Premonoid.lt_iff, uniformDimPremonoid]
      omega
    have hy_nu : ¬ (uniformDimPremonoid R).IsUnit y := by
      rw [uniformDimPremonoid_isUnit_iff]
      exact mt (uniformDimVal_eq_zero_iff y).mpr hy_pos.ne'
    have hz_nu : ¬ (uniformDimPremonoid R).IsUnit z := by
      rw [uniformDimPremonoid_isUnit_iff]
      exact mt (uniformDimVal_eq_zero_iff z).mpr hz_pos.ne'
    exact hirr y z hy_nu hlty hz_nu hltz hyz
  · rintro ⟨hnt, hindec⟩
    have hx0 : uniformDimVal (Quotient.mk (instSetoidFiniteUniformDimMod.{u_R, u} R) A) ≠ 0 := by
      intro h0
      have hx1 : Quotient.mk (instSetoidFiniteUniformDimMod.{u_R, u} R) A = 1 :=
        (uniformDimVal_eq_zero_iff _).mp h0
      rcases Quotient.exact hx1 with ⟨e⟩
      have hsub0 : Subsingleton (zeroFiniteUniformDimMod.{u_R, u} R).carrier :=
        Subsingleton.intro fun a b => by
          dsimp [zeroFiniteUniformDimMod] at a b
          exact Subsingleton.elim a b
      exact not_subsingleton_iff_nontrivial.mpr hnt e.toEquiv.subsingleton
    refine ⟨hx0, fun y z hy0 _ hz0 _ hyz => ?_⟩
    refine Quotient.inductionOn₂ y z (fun B C hy0 hz0 hyz => ?_) hy0 hz0 hyz
    rcases Quotient.exact hyz with ⟨e⟩
    have hB_nt : Nontrivial B.carrier := by
      rw [← not_subsingleton_iff_nontrivial]
      intro hsub
      apply hy0
      rw [uniformDimPremonoid_isUnit_iff]
      exact Quotient.sound ⟨linearEquivOfSubsingleton (N := PUnit.{u + 1})⟩
    have hC_nt : Nontrivial C.carrier := by
      rw [← not_subsingleton_iff_nontrivial]
      intro hsub
      apply hz0
      rw [uniformDimPremonoid_isUnit_iff]
      exact Quotient.sound ⟨linearEquivOfSubsingleton (N := PUnit.{u + 1})⟩
    have hcompl_prod :
        IsCompl (LinearMap.range (LinearMap.inl R B.carrier C.carrier))
          (LinearMap.range (LinearMap.inr R B.carrier C.carrier)) :=
      LinearMap.isCompl_range_inl_inr
    have hcompl_A := ((Submodule.orderIsoMapComap e).isCompl_iff).mp hcompl_prod
    rcases hindec _ _ hcompl_A with hL | hR
    · rcases exists_ne (0 : B.carrier) with ⟨b, hb⟩
      have hmem : e (LinearMap.inl R B.carrier C.carrier b) ∈
          (Submodule.orderIsoMapComap e)
            (LinearMap.range (LinearMap.inl R B.carrier C.carrier)) :=
        ⟨LinearMap.inl R B.carrier C.carrier b, ⟨b, rfl⟩, rfl⟩
      have hmem' : e (LinearMap.inl R B.carrier C.carrier b) ∈ (⊥ : Submodule R A.carrier) :=
        hL ▸ hmem
      rw [Submodule.mem_bot] at hmem'
      have h0 : LinearMap.inl R B.carrier C.carrier b = 0 :=
        e.injective (hmem'.trans e.map_zero.symm)
      exact hb (congrArg Prod.fst h0)
    · rcases exists_ne (0 : C.carrier) with ⟨c, hc⟩
      have hmem : e (LinearMap.inr R B.carrier C.carrier c) ∈
          (Submodule.orderIsoMapComap e)
            (LinearMap.range (LinearMap.inr R B.carrier C.carrier)) :=
        ⟨LinearMap.inr R B.carrier C.carrier c, ⟨c, rfl⟩, rfl⟩
      have hmem' : e (LinearMap.inr R B.carrier C.carrier c) ∈ (⊥ : Submodule R A.carrier) :=
        hR ▸ hmem
      rw [Submodule.mem_bot] at hmem'
      have h0 : LinearMap.inr R B.carrier C.carrier c = 0 :=
        e.injective (hmem'.trans e.map_zero.symm)
      exact hc (congrArg Prod.snd h0)

private lemma enat_finset_sum_lt_top {ι : Type*} (s : Finset ι) (f : ι → ℕ∞)
    (hf : ∀ i ∈ s, f i < ⊤) : ∑ i ∈ s, f i < ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha_lt : f a < ⊤ := hf a (Finset.mem_insert_self a s)
    have hs_lt : ∑ i ∈ s, f i < ⊤ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    generalize f a = x at ha_lt ⊢
    generalize ∑ i ∈ s, f i = y at hs_lt ⊢
    cases x <;> cases y <;> simp at ha_lt hs_lt ⊢

private noncomputable def piFiniteUniformDimMod.{u_R, u} {R : Type u_R} [Ring R]
    (l : List (FiniteUniformDimIsoClass.{u_R, u} R)) : FiniteUniformDimMod.{u_R, u} R where
  carrier := ∀ i : Fin l.length, (Quotient.out (l[i])).carrier
  finiteGoldieDim := by
    rw [Module.hasFiniteGoldieDim_iff_uniformDim_lt_top, Module.uniformDim_pi]
    refine enat_finset_sum_lt_top Finset.univ _ fun i _ => ?_
    exact (Module.hasFiniteGoldieDim_iff_uniformDim_lt_top R _).mp
      (Quotient.out (l[i])).finiteGoldieDim

private def piConsLinearEquiv {R : Type*} [Ring R] {n : ℕ}
    (N : Fin (n + 1) → Type*) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] :
    (N 0 × ∀ j : Fin n, N j.succ) ≃ₗ[R] ∀ i : Fin (n + 1), N i where
  toFun p := Fin.cases p.1 p.2
  invFun f := (f 0, fun j => f j.succ)
  left_inv p := by ext <;> rfl
  right_inv f := funext fun i => Fin.cases rfl (fun _ => rfl) i
  map_add' _ _ := funext fun i => Fin.cases rfl (fun _ => rfl) i
  map_smul' _ _ := funext fun i => Fin.cases rfl (fun _ => rfl) i

private lemma list_prod_eq_pi_class.{u_R, u} {R : Type u_R} [Ring R]
    (l : List (FiniteUniformDimIsoClass.{u_R, u} R)) :
    l.prod = Quotient.mk (instSetoidFiniteUniformDimMod.{u_R, u} R) (piFiniteUniformDimMod l) := by
  induction l with
  | nil =>
    have hsub : Subsingleton (piFiniteUniformDimMod (R := R) []).carrier := by
      dsimp [piFiniteUniformDimMod]
      infer_instance
    exact Quotient.sound ⟨linearEquivOfSubsingleton (M := PUnit.{u + 1})⟩
  | cons a xs ih =>
    rw [List.prod_cons, ih]
    have ha : a = Quotient.mk (instSetoidFiniteUniformDimMod.{u_R, u} R) (Quotient.out a) :=
      (Quotient.out_eq a).symm
    conv_lhs => rw [ha]
    refine Quotient.sound ?_
    let N : Fin (a :: xs).length → Type u := fun i => (Quotient.out ((a :: xs)[i])).carrier
    exact ⟨piConsLinearEquiv N⟩

private lemma directSum_finset_sum_apply {ι : Type*}
    {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    (s : Finset ι) (f : ι → ⨁ i, M i) (j : ι) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]

/-- **Corollary 3.3** (Tringali 2020, Corollary 4.14): every left `R`-module `M` of finite
uniform dimension decomposes as a finite direct sum (both external and internal) of indecomposable
`R`-modules. -/
theorem corollary_cat_finite_uniformDim_direct_sum.{u_R, u} {R : Type u_R} {M : Type u}
    [Ring R] [AddCommGroup M] [Module R M] [Module.HasFiniteGoldieDim R M] :
    ∃ (k : ℕ) (N : Fin k → Type u) (_ : ∀ i, AddCommGroup (N i)) (_ : ∀ i, Module R (N i))
      (W : Fin k → Submodule R M),
      Nonempty (M ≃ₗ[R] (⨁ i : Fin k, N i)) ∧
        iSupIndep W ∧ (⨆ i : Fin k, W i) = ⊤ ∧
        (∀ i, IsIndecomposableModule R (N i)) ∧
        (∀ i, IsIndecomposableModule R (W i)) := by
  by_cases hnt : Nontrivial M
  · let mM : FiniteUniformDimMod.{u_R, u} R := { carrier := M }
    let x : FiniteUniformDimIsoClass.{u_R, u} R :=
      Quotient.mk (instSetoidFiniteUniformDimMod.{u_R, u} R) mM
    have hx_nu : ¬ (uniformDimPremonoid.{u_R, u} R).IsUnit x := by
      rw [uniformDimPremonoid_isUnit_iff]
      intro h1
      rcases Quotient.exact h1 with ⟨e⟩
      have hsub0 : Subsingleton (zeroFiniteUniformDimMod.{u_R, u} R).carrier :=
        Subsingleton.intro fun a b => by
          dsimp [zeroFiniteUniformDimMod] at a b
          exact Subsingleton.elim a b
      exact not_subsingleton_iff_nontrivial.mpr hnt e.toEquiv.subsingleton
    rcases (uniformDimPremonoid_isArtinian.{u_R, u} R).exists_prod_isIrreducibleOfDegree
      (le_refl 2) hx_nu with ⟨l, _, hl_irr, hl_prod⟩
    let k := l.length
    let N : Fin k → Type u := fun i => (Quotient.out (l[i])).carrier
    have hprod_eq := list_prod_eq_pi_class l
    rw [hl_prod] at hprod_eq
    rcases Quotient.exact hprod_eq with ⟨e_pi⟩
    let e_ds : M ≃ₗ[R] (⨁ i : Fin k, N i) :=
      e_pi.trans (DirectSum.linearEquivFunOnFintype R (Fin k) N).symm
    let V : Fin k → Submodule R (⨁ i : Fin k, N i) :=
      fun i => LinearMap.range (DirectSum.lof R (Fin k) N i)
    let W : Fin k → Submodule R M :=
      fun i => (V i).map e_ds.symm.toLinearMap
    have hV_internal : DirectSum.IsInternal V := by
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      refine ⟨?_, ?_⟩
      · intro i
        rw [disjoint_iff]
        ext z
        simp only [Submodule.mem_inf, Submodule.mem_bot]
        constructor
        · rintro ⟨⟨v, rfl⟩, hz_sup⟩
          have hzero_i : (DirectSum.lof R (Fin k) N i v) i = 0 := by
            have hmem : ∀ w ∈ (⨆ (j : {j : Fin k // j ≠ i}), V j.1), w i = 0 := by
              intro w hw
              induction hw using Submodule.iSup_induction' with
              | mem j w' hw' =>
                rcases hw' with ⟨u', rfl⟩
                exact DirectSum.of_eq_of_ne j.1 i u' j.2.symm
              | zero => simp
              | add _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
            have hz_sub : (DirectSum.lof R (Fin k) N i v) ∈
                (⨆ (j : {j : Fin k // j ≠ i}), V j.1) := by
              have hle : (⨆ (j : Fin k) (_ : j ≠ i), V j) ≤
                  ⨆ (j : {j : Fin k // j ≠ i}), V j.1 :=
                iSup₂_le fun j hj => le_iSup (fun r : {r : Fin k // r ≠ i} => V r.1) ⟨j, hj⟩
              exact hle hz_sup
            exact hmem _ hz_sub
          rw [DirectSum.lof_eq_of, DirectSum.of_eq_same] at hzero_i
          subst hzero_i
          simp
        · rintro rfl
          exact ⟨(V i).zero_mem, Submodule.zero_mem _⟩
      · rw [eq_top_iff]
        intro z _
        have hz_eq : z = ∑ i : Fin k, DirectSum.lof R (Fin k) N i (z i) := by
          ext j
          rw [directSum_finset_sum_apply, Finset.sum_eq_single j]
          · rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
          · intro b _ hbj
            rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne b j _ hbj.symm]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
        rw [hz_eq]
        exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨z i, rfl⟩
    have hW_indep : iSupIndep W := by
      intro i
      have hVi : Disjoint ((Submodule.orderIsoMapComap e_ds.symm) (V i))
          ((Submodule.orderIsoMapComap e_ds.symm) (⨆ (j : Fin k) (_ : j ≠ i), V j)) := by
        rw [disjoint_iff, ← map_inf, disjoint_iff.mp (hV_internal.submodule_iSupIndep i), map_bot]
      have hsup_eq : (Submodule.orderIsoMapComap e_ds.symm) (⨆ (j : Fin k) (_ : j ≠ i), V j) =
          ⨆ (j : Fin k) (_ : j ≠ i), W j := by
        rw [map_iSup]
        refine iSup_congr fun j => ?_
        rw [map_iSup]
        rfl
      rwa [hsup_eq] at hVi
    have hW_top : (⨆ i : Fin k, W i) = ⊤ := by
      have hmap : (⨆ i : Fin k, (Submodule.orderIsoMapComap e_ds.symm) (V i)) =
          (Submodule.orderIsoMapComap e_ds.symm) (⨆ i : Fin k, V i) :=
        (map_iSup (Submodule.orderIsoMapComap e_ds.symm) V).symm
      change (⨆ i : Fin k, W i) = (⨆ i : Fin k, V i).map e_ds.symm.toLinearMap at hmap
      rw [hmap, hV_internal.submodule_iSup_eq_top, Submodule.map_top]
      exact LinearEquiv.range e_ds.symm
    have hN_indec : ∀ i : Fin k, IsIndecomposableModule R (N i) := by
      intro i
      have hirr_i : (uniformDimPremonoid.{u_R, u} R).IsIrreducible (l[i]) :=
        hl_irr (l[i]) (List.getElem_mem _)
      rw [← Quotient.out_eq (l[i])] at hirr_i
      exact (uniformDimPremonoid_isIrreducible_iff (Quotient.out (l[i]))).mp hirr_i
    have hW_indec : ∀ i : Fin k, IsIndecomposableModule R (W i) := by
      intro i
      have hlof_inj : Function.Injective (DirectSum.lof R (Fin k) N i) := by
        intro u v huv
        have happly := congrArg (fun f : ⨁ j : Fin k, N j => f i) huv
        simpa [DirectSum.lof_eq_of] using happly
      have hinj : Function.Injective
          (e_ds.symm.toLinearMap.comp (DirectSum.lof R (Fin k) N i)) :=
        e_ds.symm.injective.comp hlof_inj
      have hrange : LinearMap.range
          (e_ds.symm.toLinearMap.comp (DirectSum.lof R (Fin k) N i)) = W i := by
        rw [LinearMap.range_comp]
      let ei : N i ≃ₗ[R] W i :=
        (LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hrange)
      exact isIndecomposableModule_of_linearEquiv ei (hN_indec i)
    exact ⟨k, N, inferInstance, inferInstance, W, ⟨e_ds⟩, hW_indep, hW_top, hN_indec, hW_indec⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact ⟨0, fun _ => PUnit.{u + 1}, inferInstance, inferInstance, fun _ => ⊥,
      ⟨linearEquivOfSubsingleton⟩,
      fun i => Fin.elim0 i, Subsingleton.elim _ _, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-! ### 3. Section 3.3: Lasker–Noether and Halter-Koch's `r`-Ideal Decomposition -/

/-- Wrapper equipping `Ideal R` with its commutative intersection monoid structure
`(ℐ(R), ∩, R)`. -/
@[ext]
structure IdealInterMonoid (R : Type*) [CommRing R] where
  /-- The underlying ideal of `R`. -/
  carrier : Ideal R

instance instCommMonoidIdealInterMonoid (R : Type*) [CommRing R] :
    CommMonoid (IdealInterMonoid R) where
  mul I J := ⟨I.carrier ⊓ J.carrier⟩
  mul_assoc _ _ _ := IdealInterMonoid.ext (inf_assoc _ _ _)
  one := ⟨⊤⟩
  one_mul _ := IdealInterMonoid.ext (top_inf_eq _)
  mul_one _ := IdealInterMonoid.ext (inf_top_eq _)
  mul_comm _ _ := IdealInterMonoid.ext (inf_comm _ _)

@[simp]
private lemma idealInterMonoid_mul_carrier {R : Type*} [CommRing R]
    (I J : IdealInterMonoid R) : (I * J).carrier = I.carrier ⊓ J.carrier :=
  rfl

@[simp]
private lemma idealInterMonoid_one_carrier {R : Type*} [CommRing R] :
    (1 : IdealInterMonoid R).carrier = ⊤ :=
  rfl

/-- The divisibility premonoid on `(ℐ(R), ∩)`, ordered by
`I ≤ J ↔ ∃ X, I ∩ X = J` (`↔ J ≤ I`). -/
def idealInterPremonoid (R : Type*) [CommRing R] : Premonoid (IdealInterMonoid R) where
  le I J := ∃ X : IdealInterMonoid R, I * X = J
  le_refl _ := ⟨1, mul_one _⟩
  le_trans := by
    rintro I J K ⟨X, rfl⟩ ⟨Y, rfl⟩
    exact ⟨X * Y, (mul_assoc I X Y).symm⟩

/-- Equivalence of `I ≤ J` in `idealInterPremonoid R` with `J.carrier ≤ I.carrier`. -/
theorem idealInterPremonoid_le_iff_ge {R : Type*} [CommRing R] {I J : IdealInterMonoid R} :
    (idealInterPremonoid R).le I J ↔ J.carrier ≤ I.carrier := by
  constructor
  · rintro ⟨X, rfl⟩
    exact inf_le_left
  · intro hJI
    exact ⟨J, IdealInterMonoid.ext (inf_eq_right.mpr hJI)⟩

/-- Units of `idealInterPremonoid R` are precisely `{R}` (i.e., `I.carrier = ⊤`). -/
theorem idealInterPremonoid_isUnit_iff {R : Type*} [CommRing R] {I : IdealInterMonoid R} :
    (idealInterPremonoid R).IsUnit I ↔ I.carrier = ⊤ := by
  simp only [Premonoid.isUnit_iff, idealInterPremonoid_le_iff_ge, idealInterMonoid_one_carrier,
    top_le_iff, le_top, and_true]

/-- Quarks of `idealInterPremonoid R` are precisely the maximal ideals of `R`. -/
theorem idealInterPremonoid_isQuark_iff {R : Type*} [CommRing R] {I : IdealInterMonoid R} :
    (idealInterPremonoid R).IsQuark I ↔ I.carrier.IsMaximal := by
  simp only [Premonoid.isQuark_iff, Premonoid.lt_iff, idealInterPremonoid_isUnit_iff,
    idealInterPremonoid_le_iff_ge, Ideal.isMaximal_iff]
  constructor
  · rintro ⟨hne, hmin⟩
    refine ⟨(Ideal.ne_top_iff_one I.carrier).mp hne, fun J x hIJ hxI hxJ => ?_⟩
    by_cases hJ1 : (1 : R) ∈ J
    · exact hJ1
    · exfalso
      have hJtop : J ≠ ⊤ := (Ideal.ne_top_iff_one J).mpr hJ1
      refine hmin ⟨J⟩ hJtop ⟨hIJ, fun hJI => hxI (hJI hxJ)⟩
  · rintro ⟨h1, hmax⟩
    refine ⟨(Ideal.ne_top_iff_one I.carrier).mpr h1, fun J hJtop ⟨hIJ, hnot⟩ => ?_⟩
    have hex : ∃ x ∈ J.carrier, x ∉ I.carrier := by
      by_contra hall
      push Not at hall
      exact hnot hall
    rcases hex with ⟨x, hxJ, hxI⟩
    exact hJtop ((Ideal.eq_top_iff_one J.carrier).mpr (hmax J.carrier x hIJ hxI hxJ))

/-- An ideal `I` of a commutative ring `R` is *irreducible* if `I ≠ ⊤` and whenever
`I = J₁ ⊓ J₂`, either `I = J₁` or `I = J₂`. -/
def IsIrreducibleIdeal {R : Type*} [CommRing R] (I : Ideal R) : Prop :=
  I ≠ ⊤ ∧ ∀ J₁ J₂ : Ideal R, I = J₁ ⊓ J₂ → I = J₁ ∨ I = J₂

/-- Irreducible elements of `idealInterPremonoid R` are precisely the irreducible ideals of `R`. -/
theorem idealInterPremonoid_isIrreducible_iff {R : Type*} [CommRing R] {I : IdealInterMonoid R} :
    (idealInterPremonoid R).IsIrreducible I ↔ IsIrreducibleIdeal I.carrier := by
  rw [Premonoid.isIrreducible_iff, idealInterPremonoid_isUnit_iff, IsIrreducibleIdeal]
  simp only [Premonoid.lt_iff, idealInterPremonoid_isUnit_iff, idealInterPremonoid_le_iff_ge]
  refine and_congr_right fun _ =>
    ⟨fun h J₁ J₂ heq => ?_, fun h J₁ J₂ _ hlt₁ _ hlt₂ hprod => ?_⟩
  · by_cases h₁ : I.carrier = J₁
    · exact Or.inl h₁
    · by_cases h₂ : I.carrier = J₂
      · exact Or.inr h₂
      · exfalso
        have htop₁ : J₁ ≠ ⊤ := by rintro rfl; rw [top_inf_eq] at heq; exact h₂ heq
        have htop₂ : J₂ ≠ ⊤ := by rintro rfl; rw [inf_top_eq] at heq; exact h₁ heq
        exact h ⟨J₁⟩ ⟨J₂⟩ htop₁
          ⟨heq ▸ inf_le_left, fun hle => h₁ (le_antisymm (heq ▸ inf_le_left) hle)⟩
          htop₂
          ⟨heq ▸ inf_le_right, fun hle => h₂ (le_antisymm (heq ▸ inf_le_right) hle)⟩
          (IdealInterMonoid.ext heq.symm)
  · rcases h J₁.carrier J₂.carrier (congrArg IdealInterMonoid.carrier hprod).symm with hL | hR
    · exact hlt₁.2 (hL ▸ le_rfl)
    · exact hlt₂.2 (hR ▸ le_rfl)

/-- `idealInterPremonoid R` is Artinian if and only if `R` is a Noetherian ring. -/
theorem idealInterPremonoid_isArtinian_iff {R : Type*} [CommRing R] :
    (idealInterPremonoid R).IsArtinian ↔ IsNoetherianRing R := by
  rw [Premonoid.isArtinian_iff, isNoetherianRing_iff, isNoetherian_iff]
  have hlt : ∀ I J : IdealInterMonoid R,
      (idealInterPremonoid R).lt I J ↔ J.carrier < I.carrier := by
    intro I J
    simp only [Premonoid.lt_iff, idealInterPremonoid_le_iff_ge, lt_iff_le_not_ge]
  constructor
  · intro hArt
    have hall : ∀ A : IdealInterMonoid R, Acc (fun J K : Ideal R => K < J) A.carrier := by
      intro A
      induction A using hArt.induction with
      | h B ih =>
        exact ⟨B.carrier, fun J hltJ => ih ⟨J⟩ ((hlt ⟨J⟩ B).mpr hltJ)⟩
    exact ⟨fun I => hall ⟨I⟩⟩
  · intro hwf
    refine ⟨fun A => ?_⟩
    obtain ⟨I⟩ := A
    induction I using hwf.induction with
    | ind J ih =>
      exact ⟨⟨J⟩, fun B hltB => ih B.carrier ((hlt B ⟨J⟩).mp hltB)⟩

/-- Every irreducible ideal in a Noetherian commutative ring is primary. -/
theorem IsIrreducibleIdeal.isPrimary_of_isNoetherianRing {R : Type*} [CommRing R]
    [IsNoetherianRing R] {I : Ideal R} (hI : IsIrreducibleIdeal I) : I.IsPrimary := by
  rw [Ideal.isPrimary_iff]
  refine ⟨hI.1, fun {x y} hxy => ?_⟩
  by_cases hx : x ∈ I
  · exact Or.inl hx
  · right
    rw [Ideal.mem_radical_iff]
    let C : ℕ → Ideal R := fun n => I.colon (Ideal.span {y ^ n})
    have hC_mono : ∀ n : ℕ, C n ≤ C (n + 1) := by
      intro n z hz
      rw [Submodule.mem_colon] at hz ⊢
      intro p hp
      rcases Ideal.mem_span_singleton.mp hp with ⟨c, rfl⟩
      rw [smul_eq_mul, ← mul_assoc, pow_succ, ← mul_assoc]
      have hzym : z * y ^ n ∈ I := by
        simpa [smul_eq_mul] using hz (y ^ n) (Ideal.subset_span (Set.mem_singleton _))
      exact I.mul_mem_right c (I.mul_mem_right y hzym)
    have hwf : WellFounded (fun A B : Ideal R => B < A) :=
      isNoetherian_iff.mp (isNoetherianRing_iff.mp inferInstance)
    obtain ⟨m, hm⟩ := stabilizes_of_wellFounded_preorder
      (fun A B : Ideal R => B ≤ A) (fun _ => le_rfl) (fun h₁ h₂ => le_trans h₂ h₁)
      hwf C hC_mono
    refine ⟨m, ?_⟩
    have hinter : I = (I ⊔ Ideal.span {x}) ⊓ (I ⊔ Ideal.span {y ^ m}) := by
      refine le_antisymm (le_inf le_sup_left le_sup_left) fun a ⟨ha₁, ha₂⟩ => ?_
      rw [SetLike.mem_coe, Submodule.mem_sup] at ha₁ ha₂
      rcases ha₁ with ⟨i₁, hi₁, s₁, hs₁, rfl⟩
      rcases ha₂ with ⟨i₂, hi₂, s₂, hs₂, heq⟩
      rw [Ideal.mem_span_singleton] at hs₁ hs₂
      rcases hs₁ with ⟨r₁, rfl⟩
      rcases hs₂ with ⟨r₂, rfl⟩
      have hay : (i₁ + x * r₁) * y ∈ I := by
        rw [add_mul, mul_right_comm]
        exact I.add_mem (I.mul_mem_right y hi₁) (I.mul_mem_right r₁ hxy)
      rw [← heq, add_mul] at hay
      have hr₂_succ : r₂ ∈ C (m + 1) := by
        rw [Submodule.mem_colon]
        intro p hp
        rcases Ideal.mem_span_singleton.mp hp with ⟨c, rfl⟩
        have hsub : (i₂ * y + y ^ m * r₂ * y) - i₂ * y ∈ I :=
          I.sub_mem hay (I.mul_mem_right y hi₂)
        have hrew : (i₂ * y + y ^ m * r₂ * y) - i₂ * y = r₂ * y ^ (m + 1) := by
          rw [pow_succ]; ring
        rw [hrew] at hsub
        rw [smul_eq_mul, ← mul_assoc]
        exact I.mul_mem_right c hsub
      have hr₂_m : r₂ * y ^ m ∈ I := by
        have hmem := hm m (le_refl m) hr₂_succ
        rw [Submodule.mem_colon] at hmem
        simpa [smul_eq_mul] using hmem (y ^ m) (Ideal.subset_span (Set.mem_singleton _))
      rw [← heq]
      refine I.add_mem hi₂ ?_
      rw [mul_comm]
      exact hr₂_m
    rcases hI.2 _ _ hinter with hLx | hRy
    · exfalso
      apply hx
      rw [hLx]
      exact Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton x))
    · rw [hRy]
      exact Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton (y ^ m)))

/-- **Corollary 3.4** (Lasker–Noether theorem): in a Noetherian commutative ring `R`, every
proper ideal `I ≠ ⊤` decomposes as a finite nonempty intersection of primary ideals. -/
theorem lasker_noether_primary_decomposition {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} (hI : I ≠ ⊤) :
    (∃ l : List (IdealInterMonoid R),
      l ≠ [] ∧ (∀ J ∈ l, J.carrier.IsPrimary) ∧ l.prod.carrier = I) ∧
    (∃ s : Finset (Ideal R), s.Nonempty ∧ (∀ J ∈ s, J.IsPrimary) ∧ s.inf id = I) := by
  classical
  have hArt : (idealInterPremonoid R).IsArtinian :=
    idealInterPremonoid_isArtinian_iff.mpr inferInstance
  have hnu : ¬ (idealInterPremonoid R).IsUnit ⟨I⟩ := by
    rw [idealInterPremonoid_isUnit_iff]; exact hI
  rcases hArt.exists_prod_isIrreducibleOfDegree (le_refl 2) hnu with
    ⟨l, hl_ne, hl_irr, hl_prod⟩
  have hl_prim : ∀ J ∈ l, J.carrier.IsPrimary := fun J hJ =>
    (idealInterPremonoid_isIrreducible_iff.mp (hl_irr J hJ)).isPrimary_of_isNoetherianRing
  have hl_car : l.prod.carrier = I := congrArg IdealInterMonoid.carrier hl_prod
  refine ⟨⟨l, hl_ne, hl_prim, hl_car⟩, ?_⟩
  let s : Finset (Ideal R) := (l.map IdealInterMonoid.carrier).toFinset
  have hs_ne : s.Nonempty := by
    rcases List.exists_cons_of_ne_nil hl_ne with ⟨J, l', rfl⟩
    exact ⟨J.carrier, List.mem_toFinset.mpr List.mem_cons_self⟩
  have hs_prim : ∀ J ∈ s, J.IsPrimary := by
    intro J hJ
    rcases List.mem_map.mp (List.mem_toFinset.mp hJ) with ⟨K, hKl, rfl⟩
    exact hl_prim K hKl
  have hs_inf : s.inf id = I := by
    rw [← hl_car]
    clear hI hnu hl_ne hl_irr hl_prod hl_prim hl_car hs_ne hs_prim
    induction l with
    | nil => simp [s]
    | cons J l ih =>
      simp only [s, List.map_cons, List.toFinset_cons, Finset.inf_insert, id_eq, List.prod_cons,
        idealInterMonoid_mul_carrier] at ih ⊢
      rw [ih]
  exact ⟨s, hs_ne, hs_prim, hs_inf⟩

/-- The intersection premonoid `(r.RIdeal, ⊇)` on the `r`-ideals of a commutative monoid `M`
equipped with a weak ideal system `r` (Halter-Koch 1998, Chapter 2). -/
def rIdealPremonoid {M : Type*} [CommMonoid M] (r : WeakIdealHull M) : Premonoid r.RIdeal where
  le I J := J ≤ I
  le_refl _ := le_rfl
  le_trans hIJ hJK := le_trans hJK hIJ

/-- `I ≤ J` in `rIdealPremonoid r` holds if and only if `I * X = J` for some `r`-ideal `X`. -/
theorem rIdealPremonoid_le_iff_exists_mul {M : Type*} [CommMonoid M] (r : WeakIdealHull M)
    {I J : r.RIdeal} : (rIdealPremonoid r).le I J ↔ ∃ X : r.RIdeal, I * X = J := by
  constructor
  · intro hJI
    exact ⟨J, by rw [WeakIdealHull.RIdeal.mul_def, inf_eq_right.mpr hJI]⟩
  · rintro ⟨X, rfl⟩
    rw [WeakIdealHull.RIdeal.mul_def]
    exact inf_le_left

/-- Units of `rIdealPremonoid r` are precisely `{⊤}` (the unit `r`-ideal `M`). -/
theorem rIdealPremonoid_isUnit_iff {M : Type*} [CommMonoid M] (r : WeakIdealHull M)
    {I : r.RIdeal} : (rIdealPremonoid r).IsUnit I ↔ I = ⊤ := by
  simp only [Premonoid.isUnit_iff, rIdealPremonoid, WeakIdealHull.RIdeal.one_def, top_le_iff,
    le_top, and_true]

/-- Quarks of `rIdealPremonoid r` are precisely the maximal proper `r`-ideals of `M`. -/
theorem rIdealPremonoid_isQuark_iff {M : Type*} [CommMonoid M] (r : WeakIdealHull M)
    {I : r.RIdeal} :
    (rIdealPremonoid r).IsQuark I ↔ I ≠ ⊤ ∧ ∀ J : r.RIdeal, I < J → J = ⊤ := by
  rw [Premonoid.isQuark_iff]
  simp only [Premonoid.lt_iff, rIdealPremonoid_isUnit_iff]
  dsimp [rIdealPremonoid]
  constructor
  · rintro ⟨hI, hmin⟩
    refine ⟨hI, fun J hIJ => ?_⟩
    by_contra hJtop
    exact hmin J hJtop ⟨le_of_lt hIJ, not_le_of_gt hIJ⟩
  · rintro ⟨hI, hmax⟩
    refine ⟨hI, fun J hJtop ⟨hIJ, hnot⟩ => ?_⟩
    exact hJtop (hmax J (lt_of_le_not_ge hIJ hnot))

/-- Irreducible elements of `rIdealPremonoid r` are precisely the irreducible `r`-ideals. -/
theorem rIdealPremonoid_isIrreducible_iff {M : Type*} [CommMonoid M] (r : WeakIdealHull M)
    {I : r.RIdeal} :
    (rIdealPremonoid r).IsIrreducible I ↔ r.IsIrreducibleRIdeal I := by
  rw [Premonoid.isIrreducible_iff, WeakIdealHull.isIrreducibleRIdeal_iff]
  simp only [Premonoid.lt_iff, rIdealPremonoid_isUnit_iff]
  dsimp [rIdealPremonoid]
  refine and_congr_right fun _ =>
    ⟨fun h J₁ J₂ heq => ?_, fun h J₁ J₂ _ hlt₁ _ hlt₂ hprod => ?_⟩
  · by_cases h₁ : I = J₁
    · exact Or.inl h₁
    · by_cases h₂ : I = J₂
      · exact Or.inr h₂
      · exfalso
        have htop₁ : J₁ ≠ ⊤ := by rintro rfl; rw [top_inf_eq] at heq; exact h₂ heq
        have htop₂ : J₂ ≠ ⊤ := by rintro rfl; rw [inf_top_eq] at heq; exact h₁ heq
        exact h J₁ J₂ htop₁
          ⟨heq ▸ inf_le_left, fun hle => h₁ (le_antisymm (heq ▸ inf_le_left) hle)⟩
          htop₂
          ⟨heq ▸ inf_le_right, fun hle => h₂ (le_antisymm (heq ▸ inf_le_right) hle)⟩
          (by rw [WeakIdealHull.RIdeal.mul_def, ← heq])
  · rw [WeakIdealHull.RIdeal.mul_def] at hprod
    rcases h J₁ J₂ hprod.symm with hL | hR
    · exact hlt₁.2 (hL ▸ le_rfl)
    · exact hlt₂.2 (hR ▸ le_rfl)

/-- `rIdealPremonoid r` is Artinian if and only if `M` is `r`-Noetherian. -/
theorem rIdealPremonoid_isArtinian_iff {M : Type*} [CommMonoid M] (r : WeakIdealHull M) :
    (rIdealPremonoid r).IsArtinian ↔ r.IsNoetherian := by
  rw [Premonoid.isArtinian_iff, WeakIdealHull.isNoetherian_iff_wellFounded]
  have hlt : ∀ I J : r.RIdeal, (rIdealPremonoid r).lt I J ↔ J < I := by
    intro I J
    simp only [Premonoid.lt_iff, rIdealPremonoid, lt_iff_le_not_ge]
  constructor
  · intro hArt
    refine ⟨fun I => ?_⟩
    induction I using hArt.induction with
    | h A ih => exact ⟨A, fun J hltJ => ih J ((hlt J A).mpr hltJ)⟩
  · intro hwf
    refine ⟨fun I => ?_⟩
    induction I using hwf.induction with
    | h A ih => exact ⟨A, fun J hltJ => ih J ((hlt J A).mp hltJ)⟩

/-- **Corollary 3.5** (Halter-Koch 1998, Proposition on p. 74): in an `r`-Noetherian commutative
monoid `M`, every proper `r`-ideal `I ≠ ⊤` decomposes as a finite nonempty intersection of
irreducible `r`-ideals. -/
theorem halter_koch_r_noetherian_irreducible_decomposition {M : Type*} [CommMonoid M]
    (r : WeakIdealHull M) (hr : r.IsNoetherian) {I : r.RIdeal} (hI : I ≠ ⊤) :
    (∃ l : List r.RIdeal, l ≠ [] ∧ (∀ J ∈ l, r.IsIrreducibleRIdeal J) ∧ l.prod = I) ∧
    (∃ s : Finset r.RIdeal, s.Nonempty ∧ (∀ J ∈ s, r.IsIrreducibleRIdeal J) ∧ s.inf id = I) := by
  classical
  have hArt : (rIdealPremonoid r).IsArtinian :=
    (rIdealPremonoid_isArtinian_iff r).mpr hr
  have hnu : ¬ (rIdealPremonoid r).IsUnit I := by
    rw [rIdealPremonoid_isUnit_iff]; exact hI
  rcases hArt.exists_prod_isIrreducibleOfDegree (le_refl 2) hnu with
    ⟨l, hl_ne, hl_irr, hl_prod⟩
  have hl_irr' : ∀ J ∈ l, r.IsIrreducibleRIdeal J := fun J hJ =>
    (rIdealPremonoid_isIrreducible_iff r).mp (hl_irr J hJ)
  refine ⟨⟨l, hl_ne, hl_irr', hl_prod⟩, ?_⟩
  have hs_ne : l.toFinset.Nonempty := by
    rcases List.exists_cons_of_ne_nil hl_ne with ⟨J, l', rfl⟩
    exact ⟨J, List.mem_toFinset.mpr List.mem_cons_self⟩
  have hs_irr : ∀ J ∈ l.toFinset, r.IsIrreducibleRIdeal J := fun J hJ =>
    hl_irr' J (List.mem_toFinset.mp hJ)
  have hs_inf : l.toFinset.inf id = I := by
    rw [← hl_prod]
    clear hI hnu hl_ne hl_irr hl_prod hl_irr' hs_ne hs_irr
    induction l with
    | nil => exact WeakIdealHull.RIdeal.one_def.symm
    | cons J l ih =>
      rw [List.toFinset_cons, Finset.inf_insert, id_eq, ih, List.prod_cons,
        WeakIdealHull.RIdeal.mul_def]
  exact ⟨l.toFinset, hs_ne, hs_irr, hs_inf⟩

/-! ### 4. Section 3.4: Reduced Power Monoids -/

section ReducedPower

private lemma reducedPowerMonoid_subset_mul_left {M : Type*} [Monoid M]
    (X Y : ReducedFinPowerMonoid M) : (X : Set M) ⊆ (X * Y : ReducedFinPowerMonoid M) := by
  intro x hx
  exact ReducedFinPowerMonoid.mem_mul.mpr ⟨x, hx, 1, Y.one_mem, mul_one x⟩

private lemma reducedPowerMonoid_subset_mul_right {M : Type*} [Monoid M]
    (X Y : ReducedFinPowerMonoid M) : (Y : Set M) ⊆ (X * Y : ReducedFinPowerMonoid M) := by
  intro y hy
  exact ReducedFinPowerMonoid.mem_mul.mpr ⟨1, X.one_mem, y, hy, one_mul y⟩

private lemma reducedPowerMonoid_subset_of_div_le {M : Type*} [Monoid M]
    {X Y : ReducedFinPowerMonoid M} (h : (Premonoid.div (ReducedFinPowerMonoid M)).le X Y) :
    (X : Set M) ⊆ (Y : Set M) := by
  rcases h with ⟨U, V, rfl⟩
  exact (reducedPowerMonoid_subset_mul_right U X).trans
    (reducedPowerMonoid_subset_mul_left (U * X) V)

/-- **Proposition 3.6** (Tringali 2020, Proposition 4.11): for any monoid `M`, the reduced power
monoid `ReducedFinPowerMonoid M` (`𝒫_{fin,1}(M)`) is Dedekind-finite with trivial unit group
`{{1}}`, has Artinian divisibility premonoid, and every non-identity element factors as a nonempty
product of classical irreducibles. -/
theorem reducedPowerMonoid_dedekindFinite_and_factorable {M : Type*} [Monoid M] :
    IsDedekindFiniteMonoid (ReducedFinPowerMonoid M) ∧
    (∀ X : ReducedFinPowerMonoid M, IsUnit X ↔ X = 1) ∧
    (Premonoid.div (ReducedFinPowerMonoid M)).IsArtinian ∧
    (∀ X : ReducedFinPowerMonoid M, X ≠ 1 →
      ∃ l : List (ReducedFinPowerMonoid M),
        l ≠ [] ∧ (∀ Y ∈ l, IsClassicalIrreducible Y) ∧ l.prod = X) := by
  have hmul_one : ∀ X Y : ReducedFinPowerMonoid M, X * Y = 1 → X = 1 ∧ Y = 1 := by
    intro X Y hXY
    have h1 : ((X * Y : ReducedFinPowerMonoid M) : Set M) =
        ((1 : ReducedFinPowerMonoid M) : Set M) := congrArg SetLike.coe hXY
    have hXsub : (X : Set M) ⊆ {1} := by
      rw [← ReducedFinPowerMonoid.coe_one, ← h1]
      exact reducedPowerMonoid_subset_mul_left X Y
    have hYsub : (Y : Set M) ⊆ {1} := by
      rw [← ReducedFinPowerMonoid.coe_one, ← h1]
      exact reducedPowerMonoid_subset_mul_right X Y
    refine ⟨SetLike.coe_injective
        (Set.Subset.antisymm hXsub (Set.singleton_subset_iff.mpr X.one_mem)),
      SetLike.coe_injective
        (Set.Subset.antisymm hYsub (Set.singleton_subset_iff.mpr Y.one_mem))⟩
  have hdf : IsDedekindFiniteMonoid (ReducedFinPowerMonoid M) :=
    ⟨fun {X Y} hXY => by
      rcases hmul_one X Y hXY with ⟨rfl, rfl⟩
      exact one_mul 1⟩
  have hunit_iff : ∀ X : ReducedFinPowerMonoid M, IsUnit X ↔ X = 1 := by
    intro X
    refine ⟨?_, fun h => h ▸ isUnit_one⟩
    rintro ⟨u, hu⟩
    have h1 : (u : ReducedFinPowerMonoid M) * (u⁻¹ : (ReducedFinPowerMonoid M)ˣ) = 1 :=
      Units.mul_inv u
    rw [hu] at h1
    exact (hmul_one X _ h1).1
  have hArt : (Premonoid.div (ReducedFinPowerMonoid M)).IsArtinian := by
    have hlt_card : ∀ X Y : ReducedFinPowerMonoid M,
        (Premonoid.div (ReducedFinPowerMonoid M)).lt X Y →
          X.coe_finite.toFinset.card < Y.coe_finite.toFinset.card := by
      intro X Y hlt
      refine Finset.card_lt_card
        ⟨Set.Finite.toFinset_mono (reducedPowerMonoid_subset_of_div_le hlt.1), fun hsub => ?_⟩
      have hset : (Y : Set M) ⊆ (X : Set M) := fun y hy =>
        (X.coe_finite.mem_toFinset).mp (hsub ((Y.coe_finite.mem_toFinset).mpr hy))
      have heq : X = Y := SetLike.coe_injective
        (Set.Subset.antisymm (reducedPowerMonoid_subset_of_div_le hlt.1) hset)
      exact hlt.2 (heq ▸ (Premonoid.div (ReducedFinPowerMonoid M)).le_refl Y)
    exact Subrelation.wf
      (r := InvImage (· < ·) (fun X : ReducedFinPowerMonoid M => X.coe_finite.toFinset.card))
      (fun hxy => hlt_card _ _ hxy)
      (InvImage.wf (fun X : ReducedFinPowerMonoid M => X.coe_finite.toFinset.card) Nat.lt_wfRel.wf)
  refine ⟨hdf, hunit_iff, hArt, fun X hX1 => ?_⟩
  have hnu : ¬ (Premonoid.div (ReducedFinPowerMonoid M)).IsUnit X := by
    rw [div_isUnit_iff_of_isDedekindFinite, hunit_iff]
    exact hX1
  rcases hArt.exists_prod_isIrreducibleOfDegree (le_refl 2) hnu with
    ⟨l, hl_ne, hl_irr, hl_prod⟩
  exact ⟨l, hl_ne, fun Y hY => div_isIrreducible_iff_isClassicalIrreducible.mp (hl_irr Y hY),
    hl_prod⟩

end ReducedPower

end Papers.arxiv_2312_08145
