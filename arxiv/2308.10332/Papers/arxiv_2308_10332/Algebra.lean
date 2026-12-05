module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert S. Maier, "Boson Operator Ordering
   Identities from Generalized Stirling and Eulerian Numbers", arXiv:2308.10332,
   https://arxiv.org/abs/2308.10332, DOI: https://doi.org/10.1016/j.aam.2024.102678. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.RingTheory.WeylAlgebra.CharP
public import PaperLib.RingTheory.WeylAlgebra.Extended
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# Boson Operator Algebras, Excess Gradings, Generalized Boole Identities, and Formal Adjoint

Algebraic foundations of Robert S. Maier, *Boson Operator Ordering Identities from Generalized
Stirling and Eulerian Numbers* (`arXiv:2308.10332`): strided factorial powers, the boson algebras
$W_{\mathbb{C}}$, $\tilde W_{\mathbb{C}}$, and $W_{\mathbb{C}}(s)$, excess gradings and balanced
subalgebras, Tait–Toscano–Viskov and symmetrized identities, generalized Boole identities, and
the formal adjoint involution.
-/

public section

namespace Papers.arxiv_2308_10332

open Finset Polynomial
open WeylAlgebra (ExtendedWeylAlgebra DeformedWeylAlgebra)

/-! ### 1. Conventions: strided rising and falling factorial powers -/

section StridedFactorials
variable {R : Type*} [CommRing R]

/-- Strided rising factorial $(r)^{\overline{m}, \alpha} = \prod_{k=0}^{m-1} (r + k\alpha)$. -/
def risingStridedFactorial (α r : R) (m : ℕ) : R :=
  ∏ k ∈ Finset.range m, (r + (k : R) * α)

theorem risingStridedFactorial_def (α r : R) (m : ℕ) :
    risingStridedFactorial α r m = ∏ k ∈ Finset.range m, (r + (k : R) * α) := by rfl
@[simp, grind =] theorem risingStridedFactorial_zero (α r : R) :
    risingStridedFactorial α r 0 = 1 := by simp [risingStridedFactorial_def]
theorem risingStridedFactorial_succ (α r : R) (m : ℕ) :
    risingStridedFactorial α r (m + 1) =
      risingStridedFactorial α r m * (r + (m : R) * α) := by
  simp [risingStridedFactorial_def, Finset.prod_range_succ]
@[simp, grind =] theorem risingStridedFactorial_one (α r : R) :
    risingStridedFactorial α r 1 = r := by simp [risingStridedFactorial_succ]
@[simp, grind =] theorem risingStridedFactorial_zero_left (r : R) (m : ℕ) :
    risingStridedFactorial (0 : R) r m = r ^ m := by simp [risingStridedFactorial_def]
/-- Relation $(r)^{\overline{m}, \alpha} = (r)^{\underline{m}, -\alpha}$. -/
theorem risingStridedFactorial_eq_degenerateDescFactorial (α r : R) (m : ℕ) :
    risingStridedFactorial α r m = degenerateDescFactorial (-α) r m := by
  simp only [risingStridedFactorial_def, degenerateDescFactorial_def, mul_neg, sub_neg_eq_add]
@[simp, grind =] theorem risingStridedFactorial_one_left (r : R) (m : ℕ) :
    risingStridedFactorial (1 : R) r m = (ascPochhammer R m).eval r := by
  induction m with
  | zero => simp
  | succ m ih => rw [risingStridedFactorial_succ, ih, ascPochhammer_succ_eval, mul_one]
@[simp, grind =] theorem degenerateDescFactorial_neg_one_left (r : R) (m : ℕ) :
    degenerateDescFactorial (-1 : R) r m = (ascPochhammer R m).eval r := by
  rw [← risingStridedFactorial_eq_degenerateDescFactorial, risingStridedFactorial_one_left]
variable (R) in
@[simp, grind =] theorem degenerateDescPochhammer_neg_one (m : ℕ) :
    degenerateDescPochhammer R (-1) m = ascPochhammer R m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [degenerateDescPochhammer_succ, ih, ascPochhammer_succ_right, mul_neg, mul_one, map_neg,
      sub_neg_eq_add, map_natCast]
theorem eval_degenerateDescPochhammer_neg (α r : R) (m : ℕ) :
    (degenerateDescPochhammer R (-α) m).eval r = risingStridedFactorial α r m := by
  rw [eval_degenerateDescPochhammer, risingStridedFactorial_eq_degenerateDescFactorial]
theorem map_risingStridedFactorial {B : Type*} [CommRing B] (f : R →+* B) (α r : R) (m : ℕ) :
    f (risingStridedFactorial α r m) = risingStridedFactorial (f α) (f r) m := by
  simp [risingStridedFactorial_def, map_prod]
end StridedFactorials

/-! ### 2. Boson operator algebras -/

section BosonAlgebras

/-- The one-mode complex Weyl–Heisenberg algebra $W_{\mathbb{C}}$. -/
abbrev WeylComplex : Type := WeylAlgebra ℂ Unit
/-- The boson creation operator $a^\dagger \in W_{\mathbb{C}}$. -/
noncomputable def adag : WeylComplex := WeylAlgebra.X ℂ ()
theorem adag_def : adag = WeylAlgebra.X ℂ () := by rfl
/-- The boson annihilation operator $a \in W_{\mathbb{C}}$. -/
noncomputable def a : WeylComplex := WeylAlgebra.D ℂ ()
theorem a_def : a = WeylAlgebra.D ℂ () := by rfl
theorem weylComplex_isDomain : IsDomain WeylComplex := WeylAlgebra.isDomain_unit ℂ

/-- Fundamental Heisenberg relation $a a^\dagger = a^\dagger a + 1$ in $W_{\mathbb{C}}$. -/
@[grind =] theorem a_mul_adag : a * adag = adag * a + 1 := WeylAlgebra.D_mul_X_self ()
theorem a_mul_adag_sub : a * adag - adag * a = 1 := WeylAlgebra.D_mul_X_sub_X_mul_D_self ()
theorem a_mul_adag_pow (m : ℕ) : a * adag ^ m = adag ^ m * a + (m : ℂ) • adag ^ (m - 1) := by
  rw [Nat.cast_smul_eq_nsmul]; exact WeylAlgebra.D_mul_X_pow_self () m
theorem a_pow_mul_adag (m : ℕ) : a ^ m * adag = adag * a ^ m + (m : ℂ) • a ^ (m - 1) := by
  rw [Nat.cast_smul_eq_nsmul]; exact WeylAlgebra.D_pow_mul_X_self () m

theorem adjoin_adag_a_eq_top : Algebra.adjoin ℂ ({adag, a} : Set WeylComplex) = ⊤ := by
  have hgen : WeylAlgebra.generators ℂ Unit = ({adag, a} : Set WeylComplex) := by
    ext w; rw [WeylAlgebra.mem_generators_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      adag_def, a_def]
    exact ⟨by rintro (⟨⟨⟩, rfl⟩ | ⟨⟨⟩, rfl⟩) <;> simp,
      by rintro (rfl | rfl) <;> [exact Or.inl ⟨(), rfl⟩; exact Or.inr ⟨(), rfl⟩]⟩
  rw [← hgen]; exact WeylAlgebra.adjoin_generators_eq_top ℂ Unit

/-- General anti-normal-to-normal ordering identity in `WeylAlgebra R Unit`. -/
theorem weylAlgebra_D_pow_mul_X_pow {R : Type*} [CommSemiring R] (m n : ℕ) :
    WeylAlgebra.D R () ^ m * WeylAlgebra.X R () ^ n =
      ∑ l ∈ Finset.range (min m n + 1),
        ((l.factorial : R) * (m.choose l : R) * (n.choose l : R)) •
          (WeylAlgebra.X R () ^ (n - l) * WeylAlgebra.D R () ^ (m - l)) := by
  let X := WeylAlgebra.X R (); let D := WeylAlgebra.D R ()
  let c (k l : ℕ) : R := (l.factorial : R) * (k.choose l : R) * (n.choose l : R)
  have hbound : ∀ m' : ℕ, D ^ m' * X ^ n =
      ∑ l ∈ Finset.range (m' + 1), c m' l • (X ^ (n - l) * D ^ (m' - l)) := by
    intro m'; induction m' with
    | zero => simp [c, X, D]
    | succ m' ih =>
      rw [pow_succ', mul_assoc, ih, Finset.mul_sum]
      let f1 (l : ℕ) := c m' l • (X ^ (n - l) * D ^ (m' + 1 - l))
      let f2 (l : ℕ) := ((l.factorial : R) *
        (if l = 0 then (0 : R) else (m'.choose (l - 1) : R)) * (n.choose l : R)) •
          (X ^ (n - l) * D ^ (m' + 1 - l))
      have hterm : ∀ l ∈ Finset.range (m' + 1),
          D * (c m' l • (X ^ (n - l) * D ^ (m' - l))) = f1 l + f2 (l + 1) := fun l hl ↦ by
        have hlm : l ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        dsimp only [f1, f2]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Nat.add_sub_add_right]
        rw [mul_smul_comm, ← mul_assoc, WeylAlgebra.D_mul_X_pow_self, add_mul,
          mul_assoc (X ^ (n - l)), ← pow_succ', show m' - l + 1 = m' + 1 - l by omega,
          smul_mul_assoc, smul_add, ← Nat.cast_smul_eq_nsmul R, smul_smul]
        congr 1; rw [show n - l - 1 = n - (l + 1) by omega, Nat.factorial_succ]; push_cast
        have hcast : (n.choose l : R) * ((n - l : ℕ) : R) =
            (n.choose (l + 1) : R) * ((l + 1 : ℕ) : R) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, (Nat.choose_succ_right_eq n l).symm]
        congr 1; rw [show c m' l * ((n - l : ℕ) : R) =
            (l.factorial : R) * (m'.choose l : R) * ((n.choose l : R) * ((n - l : ℕ) : R)) by
          dsimp only [c]; ring, hcast]; push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        show ∑ l ∈ Finset.range (m' + 1), f1 l = ∑ l ∈ Finset.range (m' + 2), f1 l from by
          rw [Finset.sum_range_succ _ (m' + 1)]; simp [f1, c],
        show ∑ l ∈ Finset.range (m' + 1), f2 (l + 1) = ∑ l ∈ Finset.range (m' + 2), f2 l from by
          symm; rw [Finset.sum_range_succ']; simp [f2], ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; dsimp only [f1, f2]; rw [← add_smul]; congr 1
      cases l <;> [simp [c]; (dsimp only [c]; rw [Nat.choose_succ_succ]; push_cast; simp; ring)]
  rw [hbound m]; symm
  refine Finset.sum_subset (fun l hl ↦ Finset.mem_range.mpr (by
    have hlt := Finset.mem_range.mp hl; omega)) fun l hl hnot ↦ ?_
  simp only [Finset.mem_range] at hl hnot
  simp [Nat.choose_eq_zero_of_lt (by omega : n < l)]

/-- Anti-normal-to-normal ordering identity in $W_{\mathbb{C}}$. -/
theorem a_pow_mul_adag_pow (m n : ℕ) :
    a ^ m * adag ^ n =
      ∑ l ∈ Finset.range (min m n + 1),
        ((l.factorial : ℂ) * (m.choose l : ℂ) * (n.choose l : ℂ)) •
          (adag ^ (n - l) * a ^ (m - l)) := by
  simpa [a_def, adag_def] using weylAlgebra_D_pow_mul_X_pow (R := ℂ) m n

/-- The extended boson Weyl algebra $\tilde W_{\mathbb{C}}$ with complex powers $x^\alpha$. -/
abbrev ExtendedWeylComplex : Type := ExtendedWeylAlgebra ℂ ℂ (AddMonoidHom.id ℂ) (1 : ℂ)
/-- The coordinate power generator $x^\alpha \in \tilde W_{\mathbb{C}}$. -/
noncomputable def xPow (α : ℂ) : ExtendedWeylComplex :=
  ExtendedWeylAlgebra.xPow (AddMonoidHom.id ℂ) 1 α
theorem xPow_def (α : ℂ) : xPow α = ExtendedWeylAlgebra.xPow (AddMonoidHom.id ℂ) 1 α := by rfl
/-- The differential generator $D \in \tilde W_{\mathbb{C}}$. -/
noncomputable def Dx : ExtendedWeylComplex := ExtendedWeylAlgebra.D (AddMonoidHom.id ℂ) 1
theorem Dx_def : Dx = ExtendedWeylAlgebra.D (AddMonoidHom.id ℂ) 1 := by rfl
/-- The Euler operator $\theta = x D \in \tilde W_{\mathbb{C}}$. -/
noncomputable def eulerOpTilde : ExtendedWeylComplex :=
  ExtendedWeylAlgebra.eulerOp (AddMonoidHom.id ℂ) 1
private theorem eulerOpTilde_unfold :
    eulerOpTilde = ExtendedWeylAlgebra.eulerOp (AddMonoidHom.id ℂ) 1 := by rfl
theorem eulerOpTilde_def : eulerOpTilde = xPow 1 * Dx := by
  rw [eulerOpTilde_unfold, ExtendedWeylAlgebra.eulerOp_def, xPow_def, Dx_def]

theorem extendedWeylComplex_isDomain : IsDomain ExtendedWeylComplex := by
  let f : ℂ →+ ℝ × ℝ := ⟨⟨fun z ↦ (z.re, z.im), rfl⟩, fun _ _ ↦ rfl⟩
  have : UniqueSums ℂ := UniqueSums.of_injective_addHom f.toAddHom (fun _ _ h ↦
    Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) inferInstance
  exact ExtendedWeylAlgebra.isDomain_of_uniqueSums

@[simp, grind =] theorem xPow_zero : xPow 0 = 1 := ExtendedWeylAlgebra.xPow_zero
@[simp, grind =] theorem xPow_mul_xPow (α β : ℂ) : xPow α * xPow β = xPow (α + β) :=
  ExtendedWeylAlgebra.xPow_mul_xPow α β
@[simp, grind =] theorem xPow_pow (α : ℂ) (n : ℕ) : xPow α ^ n = xPow ((n : ℂ) * α) := by
  simp [xPow_def, nsmul_eq_mul]
@[simp, grind =] theorem Dx_mul_xPow (α : ℂ) : Dx * xPow α = xPow α * Dx + α • xPow (α - 1) :=
  ExtendedWeylAlgebra.D_mul_xPow α
theorem Dx_mul_xPow_neg_one_sub : Dx * xPow (-1) - xPow (-1) * Dx = -(xPow (-1) ^ 2) := by
  rw [Dx_mul_xPow, add_sub_cancel_left, xPow_pow]; norm_num [neg_one_smul]
@[simp, grind =] theorem eulerOpTilde_mul_xPow (α : ℂ) :
    eulerOpTilde * xPow α = xPow α * (eulerOpTilde + α • 1) :=
  ExtendedWeylAlgebra.eulerOp_mul_xPow α

/-- Canonical embedding $W_{\mathbb{C}} \hookrightarrow \tilde W_{\mathbb{C}}$
sending $a^\dagger \mapsto x$ and $a \mapsto D$. -/
noncomputable def toExtendedWeylComplex : WeylComplex →ₐ[ℂ] ExtendedWeylComplex :=
  ExtendedWeylAlgebra.toExtendedWeyl (R := ℂ) (E := ℂ) (φ := AddMonoidHom.id ℂ) (step := 1) rfl
theorem toExtendedWeylComplex_def : toExtendedWeylComplex =
    ExtendedWeylAlgebra.toExtendedWeyl (R := ℂ) (E := ℂ) (φ := AddMonoidHom.id ℂ)
      (step := 1) rfl := by rfl
@[simp, grind =] theorem toExtendedWeylComplex_adag : toExtendedWeylComplex adag = xPow 1 :=
  ExtendedWeylAlgebra.toExtendedWeyl_X rfl
@[simp, grind =] theorem toExtendedWeylComplex_a : toExtendedWeylComplex a = Dx :=
  ExtendedWeylAlgebra.toExtendedWeyl_D rfl
theorem toExtendedWeylComplex_eulerOp : toExtendedWeylComplex (adag * a) = eulerOpTilde := by
  simp [eulerOpTilde_def]
theorem toExtendedWeylComplex_injective : Function.Injective toExtendedWeylComplex :=
  ExtendedWeylAlgebra.toExtendedWeyl_injective rfl fun m n h ↦ by simpa [nsmul_eq_mul] using h

theorem toExtendedWeylComplex_range :
    toExtendedWeylComplex.range = Algebra.adjoin ℂ ({xPow 1, Dx} : Set ExtendedWeylComplex) := by
  refine le_antisymm ?_ (Algebra.adjoin_le fun z hz ↦ ?_)
  · rintro _ ⟨w, rfl⟩; rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    induction w using WeylAlgebra.induction_on with
    | halg r => rw [AlgHom.map_algebraMap]; exact Subalgebra.algebraMap_mem _ r
    | hX i =>
      cases i; rw [← adag_def, toExtendedWeylComplex_adag]; exact Algebra.subset_adjoin (by simp)
    | hD i =>
      cases i; rw [← a_def, toExtendedWeylComplex_a]; exact Algebra.subset_adjoin (by simp)
    | hadd _ _ hu hv => rw [map_add]; exact Subalgebra.add_mem _ hu hv
    | hmul _ _ hu hv => rw [map_mul]; exact Subalgebra.mul_mem _ hu hv
  · rcases hz with rfl | rfl <;>
      [exact ⟨adag, toExtendedWeylComplex_adag⟩; exact ⟨a, toExtendedWeylComplex_a⟩]

/-- Canonical isomorphism between `WeylComplex` and `ℂ⟨x, D⟩ ⊆ \tilde W_ℂ`. -/
noncomputable def weylComplexEquivAdjoin :
    WeylComplex ≃ₐ[ℂ] Algebra.adjoin ℂ ({xPow 1, Dx} : Set ExtendedWeylComplex) :=
  (AlgEquiv.ofInjective toExtendedWeylComplex toExtendedWeylComplex_injective).trans
    (Subalgebra.equivOfEq _ _ toExtendedWeylComplex_range)

/-- Canonical embedding of $W_{\mathbb{C}}(s)$ (`s : ℕ`) into $W_{\mathbb{C}}$. -/
noncomputable def deformedToWeylComplex (s : ℕ) : DeformedWeylAlgebra ℂ s →ₐ[ℂ] WeylComplex :=
  DeformedWeylAlgebra.toWeylAlgebra ℂ s
theorem deformedToWeylComplex_def (s : ℕ) :
    deformedToWeylComplex s = DeformedWeylAlgebra.toWeylAlgebra ℂ s := by rfl
@[simp, grind =] theorem deformedToWeylComplex_V (s : ℕ) :
    deformedToWeylComplex s (DeformedWeylAlgebra.V ℂ s) = adag :=
  DeformedWeylAlgebra.toWeylAlgebra_V ℂ s
@[simp, grind =] theorem deformedToWeylComplex_U (s : ℕ) :
    deformedToWeylComplex s (DeformedWeylAlgebra.U ℂ s) = adag ^ s * a :=
  DeformedWeylAlgebra.toWeylAlgebra_U ℂ s
theorem deformedToWeylComplex_injective (s : ℕ) :
    Function.Injective (deformedToWeylComplex s) :=
  DeformedWeylAlgebra.toWeylAlgebra_injective ℂ s
/-- At deformation exponent `s = 0`, `DeformedWeylAlgebra ℂ 0` is isomorphic to `WeylComplex`. -/
noncomputable def deformedZeroEquiv : DeformedWeylAlgebra ℂ 0 ≃ₐ[ℂ] WeylComplex :=
  DeformedWeylAlgebra.zeroAlgEquiv ℂ

/-- Canonical embedding of $W_{\mathbb{C}}(s)$ (`s : ℕ`) into $\tilde W_{\mathbb{C}}$. -/
noncomputable def deformedToExtendedWeylComplex (s : ℕ) :
    DeformedWeylAlgebra ℂ s →ₐ[ℂ] ExtendedWeylComplex :=
  DeformedWeylAlgebra.toExtendedWeyl (R := ℂ) (AddMonoidHom.id ℂ) 1 s rfl
theorem deformedToExtendedWeylComplex_def (s : ℕ) : deformedToExtendedWeylComplex s =
    DeformedWeylAlgebra.toExtendedWeyl (R := ℂ) (AddMonoidHom.id ℂ) 1 s rfl := by rfl
@[simp, grind =] theorem deformedToExtendedWeylComplex_V (s : ℕ) :
    deformedToExtendedWeylComplex s (DeformedWeylAlgebra.V ℂ s) = xPow 1 :=
  DeformedWeylAlgebra.toExtendedWeyl_V (AddMonoidHom.id ℂ) 1 s rfl
@[simp, grind =] theorem deformedToExtendedWeylComplex_U (s : ℕ) :
    deformedToExtendedWeylComplex s (DeformedWeylAlgebra.U ℂ s) = xPow (s : ℂ) * Dx := by
  simp [deformedToExtendedWeylComplex_def, xPow_def, Dx_def, nsmul_eq_mul]
theorem deformedToExtendedWeylComplex_injective (s : ℕ) :
    Function.Injective (deformedToExtendedWeylComplex s) :=
  DeformedWeylAlgebra.toExtendedWeyl_injective (AddMonoidHom.id ℂ) 1 s rfl
    fun m n h ↦ by simpa [nsmul_eq_mul] using h
theorem deformedToExtendedWeylComplex_eq_comp (s : ℕ) :
    deformedToExtendedWeylComplex s = toExtendedWeylComplex.comp (deformedToWeylComplex s) := by
  apply DeformedWeylAlgebra.algHom_ext <;> simp

/-- For arbitrary $s \in \mathbb{C}$, $[x^s D, x] = x^s$ in $\tilde W_{\mathbb{C}}$. -/
theorem commutator_xPow_mul_Dx_xPow_one (s : ℂ) :
    (xPow s * Dx) * xPow 1 - xPow 1 * (xPow s * Dx) = xPow s := by
  simpa [xPow_def, Dx_def] using ExtendedWeylAlgebra.commutator_xPow_mul_D_xPow_step
    (R := ℂ) (E := ℂ) (φ := AddMonoidHom.id ℂ) (step := (1 : ℂ)) s

/-- The subalgebra of $\tilde W_{\mathbb{C}}$ generated by $x$, $x^s$, and $x^s D$. -/
noncomputable def deformedSubalgebra (s : ℂ) : Subalgebra ℂ ExtendedWeylComplex :=
  Algebra.adjoin ℂ {xPow 1, xPow s, xPow s * Dx}
theorem deformedSubalgebra_def (s : ℂ) :
    deformedSubalgebra s = Algebra.adjoin ℂ {xPow 1, xPow s, xPow s * Dx} := by rfl

theorem deformedSubalgebra_natCast_eq_range (s : ℕ) :
    deformedSubalgebra (s : ℂ) = (deformedToExtendedWeylComplex s).range := by
  refine le_antisymm (Algebra.adjoin_le fun z hz ↦ ?_) ?_
  · rcases hz with rfl | rfl | rfl
    · exact ⟨DeformedWeylAlgebra.V ℂ s, deformedToExtendedWeylComplex_V s⟩
    · exact ⟨DeformedWeylAlgebra.V ℂ s ^ s, by simp⟩
    · exact ⟨DeformedWeylAlgebra.U ℂ s, deformedToExtendedWeylComplex_U s⟩
  · rintro _ ⟨w, rfl⟩; rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    induction w using DeformedWeylAlgebra.induction_on with
    | halg r => rw [AlgHom.map_algebraMap]; exact Subalgebra.algebraMap_mem _ r
    | hV => rw [deformedToExtendedWeylComplex_V]; exact Algebra.subset_adjoin (by simp)
    | hU => rw [deformedToExtendedWeylComplex_U]; exact Algebra.subset_adjoin (by simp)
    | hadd _ _ hu hv => rw [map_add]; exact Subalgebra.add_mem _ hu hv
    | hmul _ _ hu hv => rw [map_mul]; exact Subalgebra.mul_mem _ hu hv
end BosonAlgebras

/-! ### 3. Excess gradings and balanced subalgebras -/

section ExcessGrading

/-- The $\mathbb{C}$-submodule of $W_{\mathbb{C}}$ of elements of integer excess $e$. -/
noncomputable def intExcessSubmodule (e : ℤ) : Submodule ℂ WeylComplex where
  carrier := {w | ∀ i j : ℕ, WeylAlgebra.pbwCoeff w i j ≠ 0 → (i : ℤ) - (j : ℤ) = e}
  zero_mem' i j h := (h (WeylAlgebra.pbwCoeff_zero i j)).elim
  add_mem' {u v} hu hv i j h := by
    rw [WeylAlgebra.pbwCoeff_add] at h
    by_cases hu0 : WeylAlgebra.pbwCoeff u i j = 0
    · rw [hu0, zero_add] at h; exact hv i j h
    · exact hu i j hu0
  smul_mem' c u hu i j h := by
    rw [WeylAlgebra.pbwCoeff_smul] at h; exact hu i j (right_ne_zero_of_mul h)

theorem intExcessSubmodule_def (e : ℤ) : (intExcessSubmodule e : Set WeylComplex) =
    {w | ∀ i j : ℕ, WeylAlgebra.pbwCoeff w i j ≠ 0 → (i : ℤ) - (j : ℤ) = e} := by rfl
@[simp, grind =] theorem mem_intExcessSubmodule_iff {e : ℤ} {w : WeylComplex} :
    w ∈ intExcessSubmodule e ↔
      ∀ i j : ℕ, WeylAlgebra.pbwCoeff w i j ≠ 0 → (i : ℤ) - (j : ℤ) = e := Iff.rfl

/-- The $\mathbb{C}$-submodule of $\tilde W_{\mathbb{C}}$ of elements of complex excess $e$. -/
noncomputable def excessSubmoduleTilde (e : ℂ) : Submodule ℂ ExtendedWeylComplex :=
  ExtendedWeylAlgebra.excessSubmodule ℂ ℂ (AddMonoidHom.id ℂ) 1 e
theorem excessSubmoduleTilde_def (e : ℂ) : excessSubmoduleTilde e =
    ExtendedWeylAlgebra.excessSubmodule ℂ ℂ (AddMonoidHom.id ℂ) 1 e := by rfl
@[simp, grind =] theorem mem_excessSubmoduleTilde_iff {e : ℂ} {w : ExtendedWeylComplex} :
    w ∈ excessSubmoduleTilde e ↔
      ∀ (α : ℂ) (k : ℕ), ExtendedWeylAlgebra.pbwCoeff w α k ≠ 0 → α - (k : ℂ) = e := by
  simp [excessSubmoduleTilde_def, ExtendedWeylAlgebra.mem_excessSubmodule_iff, nsmul_eq_mul]

/-- The balanced $\mathbb{C}$-subalgebra $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$ of excess $0$. -/
noncomputable def balancedSubalgebraTilde : Subalgebra ℂ ExtendedWeylComplex :=
  ExtendedWeylAlgebra.balancedSubalgebra ℂ ℂ (AddMonoidHom.id ℂ) 1
theorem balancedSubalgebraTilde_def : balancedSubalgebraTilde =
    ExtendedWeylAlgebra.balancedSubalgebra ℂ ℂ (AddMonoidHom.id ℂ) 1 := by rfl
@[simp, grind =] theorem mem_balancedSubalgebraTilde_iff {w : ExtendedWeylComplex} :
    w ∈ balancedSubalgebraTilde ↔
      ∀ (α : ℂ) (k : ℕ), ExtendedWeylAlgebra.pbwCoeff w α k ≠ 0 → α - (k : ℂ) = 0 := by
  simp [balancedSubalgebraTilde_def, ExtendedWeylAlgebra.mem_balancedSubalgebra_iff, nsmul_eq_mul]

theorem xPow_mem_excessSubmoduleTilde (α : ℂ) : xPow α ∈ excessSubmoduleTilde α :=
  ExtendedWeylAlgebra.xPow_mem_excessSubmodule α
theorem Dx_mem_excessSubmoduleTilde : Dx ∈ excessSubmoduleTilde (-1) :=
  ExtendedWeylAlgebra.D_mem_excessSubmodule
theorem mul_mem_excessSubmoduleTilde {e₁ e₂ : ℂ} {u v : ExtendedWeylComplex}
    (hu : u ∈ excessSubmoduleTilde e₁) (hv : v ∈ excessSubmoduleTilde e₂) :
    u * v ∈ excessSubmoduleTilde (e₁ + e₂) := ExtendedWeylAlgebra.mul_mem_excessSubmodule hu hv
theorem pow_mem_excessSubmoduleTilde {e : ℂ} {w : ExtendedWeylComplex}
    (hw : w ∈ excessSubmoduleTilde e) (n : ℕ) : w ^ n ∈ excessSubmoduleTilde ((n : ℂ) * e) := by
  simpa [nsmul_eq_mul] using ExtendedWeylAlgebra.pow_mem_excessSubmodule hw n
theorem eulerOpTilde_mem_balancedSubalgebraTilde : eulerOpTilde ∈ balancedSubalgebraTilde :=
  ExtendedWeylAlgebra.eulerOp_mem_balancedSubalgebra

private theorem pbwCoeff_toExtendedWeylComplex_aux (w : WeylComplex) (α : ℂ) (j : ℕ) :
    ExtendedWeylAlgebra.pbwCoeff (toExtendedWeylComplex w) α j =
      ∑ p ∈ (WeylAlgebra.pbwCoeffFinsupp w).support,
        if α = (p.1 : ℂ) ∧ j = p.2 then WeylAlgebra.pbwCoeff w p.1 p.2 else 0 := by
  classical
  conv_lhs => rw [← WeylAlgebra.sum_pbwCoeff_eq w, map_sum,
    ExtendedWeylAlgebra.pbwCoeff_finset_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, ExtendedWeylAlgebra.pbwCoeff_smul, map_mul, map_pow, map_pow, ← adag_def,
    ← a_def, toExtendedWeylComplex_adag, toExtendedWeylComplex_a, xPow_pow, mul_one, xPow_def,
    Dx_def, ExtendedWeylAlgebra.pbwCoeff_xPow_mul_D_pow]
  split_ifs <;> simp

theorem pbwCoeff_toExtendedWeylComplex_natCast (w : WeylComplex) (i j : ℕ) :
    ExtendedWeylAlgebra.pbwCoeff (toExtendedWeylComplex w) (i : ℂ) j =
      WeylAlgebra.pbwCoeff w i j := by
  classical
  rw [pbwCoeff_toExtendedWeylComplex_aux]
  by_cases hmem : (i, j) ∈ (WeylAlgebra.pbwCoeffFinsupp w).support
  · rw [Finset.sum_eq_single (i, j) (fun p _ hp ↦ ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦
      (hp (Prod.ext (Nat.cast_injective h1).symm h2.symm)).elim) (fun hn ↦ (hn hmem).elim)]
    simp
  · rw [Finset.sum_eq_zero fun p hp ↦ ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦
      (hmem (by rcases p with ⟨p1, p2⟩; cases Nat.cast_injective h1; cases h2; exact hp)).elim]
    simpa [WeylAlgebra.pbwCoeffFinsupp_apply] using (Finsupp.notMem_support_iff.mp hmem).symm

theorem pbwCoeff_toExtendedWeylComplex_eq_zero (w : WeylComplex) {α : ℂ}
    (hα : ∀ i : ℕ, α ≠ (i : ℂ)) (j : ℕ) :
    ExtendedWeylAlgebra.pbwCoeff (toExtendedWeylComplex w) α j = 0 := by
  rw [pbwCoeff_toExtendedWeylComplex_aux]
  exact Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ (hα p.1 h1).elim

theorem toExtendedWeylComplex_mem_excessSubmoduleTilde_iff {e : ℤ} {w : WeylComplex} :
    toExtendedWeylComplex w ∈ excessSubmoduleTilde (e : ℂ) ↔ w ∈ intExcessSubmodule e := by
  rw [mem_excessSubmoduleTilde_iff, mem_intExcessSubmodule_iff]
  refine ⟨fun h i j hij ↦ Int.cast_injective (by
      push_cast; exact h (i : ℂ) j (by rwa [pbwCoeff_toExtendedWeylComplex_natCast])),
    fun h α k hne ↦ ?_⟩
  by_cases hnat : ∃ i : ℕ, α = (i : ℂ)
  · obtain ⟨i, rfl⟩ := hnat; rw [pbwCoeff_toExtendedWeylComplex_natCast] at hne
    exact_mod_cast h i k hne
  · push Not at hnat; exact (hne (pbwCoeff_toExtendedWeylComplex_eq_zero w hnat k)).elim

theorem adag_mem_intExcessSubmodule : adag ∈ intExcessSubmodule 1 := by
  rw [← toExtendedWeylComplex_mem_excessSubmoduleTilde_iff, toExtendedWeylComplex_adag,
    Int.cast_one]; exact xPow_mem_excessSubmoduleTilde 1
theorem a_mem_intExcessSubmodule : a ∈ intExcessSubmodule (-1) := by
  rw [← toExtendedWeylComplex_mem_excessSubmoduleTilde_iff, toExtendedWeylComplex_a,
    Int.cast_neg, Int.cast_one]; exact Dx_mem_excessSubmoduleTilde

/-- Multiplication in $W_{\mathbb{C}}$ respects the $\mathbb{Z}$-excess grading. -/
theorem mul_mem_intExcessSubmodule {e₁ e₂ : ℤ} {u v : WeylComplex}
    (hu : u ∈ intExcessSubmodule e₁) (hv : v ∈ intExcessSubmodule e₂) :
    u * v ∈ intExcessSubmodule (e₁ + e₂) := by
  rw [← toExtendedWeylComplex_mem_excessSubmoduleTilde_iff, map_mul, Int.cast_add]
  exact mul_mem_excessSubmoduleTilde (toExtendedWeylComplex_mem_excessSubmoduleTilde_iff.mpr hu)
    (toExtendedWeylComplex_mem_excessSubmoduleTilde_iff.mpr hv)
theorem pow_mem_intExcessSubmodule {e : ℤ} {w : WeylComplex}
    (hw : w ∈ intExcessSubmodule e) (n : ℕ) : w ^ n ∈ intExcessSubmodule ((n : ℤ) * e) := by
  rw [← toExtendedWeylComplex_mem_excessSubmoduleTilde_iff, map_pow, Int.cast_mul,
    Int.cast_natCast]
  exact pow_mem_excessSubmoduleTilde (toExtendedWeylComplex_mem_excessSubmoduleTilde_iff.mpr hw) n
theorem adag_pow_mul_a_pow_mem_intExcessSubmodule (i j : ℕ) :
    adag ^ i * a ^ j ∈ intExcessSubmodule ((i : ℤ) - j) := by
  have h := mul_mem_intExcessSubmodule (pow_mem_intExcessSubmodule adag_mem_intExcessSubmodule i)
    (pow_mem_intExcessSubmodule a_mem_intExcessSubmodule j)
  rwa [mul_one, mul_neg_one, ← sub_eq_add_neg] at h

/-- Every element of $W_{\mathbb{C}}$ decomposes into homogeneous excess components. -/
theorem exists_sum_intExcessSubmodule (w : WeylComplex) :
    ∃ (S : Finset ℤ) (f : ℤ → WeylComplex),
      (∀ e ∈ S, f e ∈ intExcessSubmodule e) ∧ w = ∑ e ∈ S, f e := by
  classical
  let supp := (WeylAlgebra.pbwCoeffFinsupp w).support
  let g : ℕ × ℕ → ℤ := fun p ↦ (p.1 : ℤ) - (p.2 : ℤ)
  let h : ℕ × ℕ → WeylComplex := fun p ↦ WeylAlgebra.pbwCoeff w p.1 p.2 • (adag ^ p.1 * a ^ p.2)
  refine ⟨supp.image g, fun e ↦ ∑ p ∈ supp with g p = e, h p, fun e _ ↦
    Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _ ?_, ?_⟩
  · simpa [← (Finset.mem_filter.mp hp).2] using adag_pow_mul_a_pow_mem_intExcessSubmodule p.1 p.2
  · rw [Finset.sum_fiberwise_of_maps_to (s := supp) (t := supp.image g)
      (fun p hp ↦ Finset.mem_image_of_mem _ hp) h]
    simpa [h, adag_def, a_def, supp] using (WeylAlgebra.sum_pbwCoeff_eq w).symm

/-- Homogeneous excess components of a vanishing sum in $W_{\mathbb{C}}$ vanish individually. -/
theorem eq_zero_of_sum_intExcessSubmodule_eq_zero {S : Finset ℤ} {f : ℤ → WeylComplex}
    (hf : ∀ e ∈ S, f e ∈ intExcessSubmodule e) (hsum : ∑ e ∈ S, f e = 0) :
    ∀ e ∈ S, f e = 0 := by
  intro e he; apply WeylAlgebra.pbwCoeff_ext; intro i j; rw [WeylAlgebra.pbwCoeff_zero]
  by_cases heij : (i : ℤ) - (j : ℤ) = e
  · have hpbw := congrArg (fun u ↦ WeylAlgebra.pbwCoeff u i j) hsum
    rw [WeylAlgebra.pbwCoeff_finset_sum, WeylAlgebra.pbwCoeff_zero,
      Finset.sum_eq_single e] at hpbw
    · exact hpbw
    · exact fun e' he' hne ↦ not_not.mp fun h0 ↦ hne (heij.symm.trans (hf e' he' i j h0)).symm
    · exact fun hnot ↦ (hnot he).elim
  · exact not_not.mp fun h0 ↦ heij (hf e he i j h0)

/-- Every element of $\tilde W_{\mathbb{C}}$ decomposes into homogeneous excess components. -/
theorem exists_sum_excessSubmoduleTilde (w : ExtendedWeylComplex) :
    ∃ (S : Finset ℂ) (f : ℂ → ExtendedWeylComplex),
      (∀ e ∈ S, f e ∈ excessSubmoduleTilde e) ∧ w = ∑ e ∈ S, f e := by
  classical
  let S : Finset ℂ := w.toFinsupp.support.biUnion fun k ↦
    (TauCeti.OreExtension.coeff w k).coeff.support.image fun α ↦ α - (k : ℂ)
  refine ⟨S, fun e ↦ ∑ k ∈ w.toFinsupp.support,
    ∑ α ∈ (TauCeti.OreExtension.coeff w k).coeff.support with α - (k : ℂ) = e,
      ExtendedWeylAlgebra.pbwCoeff w α k • (xPow α * Dx ^ k),
    fun e _ ↦ Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun α hα ↦ ?_, ?_⟩
  · have hmul := mul_mem_excessSubmoduleTilde (xPow_mem_excessSubmoduleTilde α)
      (pow_mem_excessSubmoduleTilde Dx_mem_excessSubmoduleTilde k)
    rw [mul_neg_one, ← sub_eq_add_neg, (Finset.mem_filter.mp hα).2] at hmul
    exact Submodule.smul_mem _ _ hmul
  · symm; rw [Finset.sum_comm]; conv_rhs => rw [← ExtendedWeylAlgebra.sum_pbwCoeff_eq w]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simpa [xPow_def, Dx_def] using Finset.sum_fiberwise_of_maps_to
      (s := (TauCeti.OreExtension.coeff w k).coeff.support) (t := S)
      (fun α hα ↦ Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image_of_mem _ hα⟩)
      (fun α ↦ ExtendedWeylAlgebra.pbwCoeff w α k • (xPow α * Dx ^ k))

theorem eq_zero_of_sum_excessSubmoduleTilde_eq_zero {S : Finset ℂ}
    {f : ℂ → ExtendedWeylComplex} (hf : ∀ e ∈ S, f e ∈ excessSubmoduleTilde e)
    (hsum : ∑ e ∈ S, f e = 0) : ∀ e ∈ S, f e = 0 := by
  intro e he; rw [ExtendedWeylAlgebra.ext_pbwCoeff]; intro α k
  rw [ExtendedWeylAlgebra.pbwCoeff_zero]
  by_cases hαk : α - (k : ℂ) = e
  · have hpbw := congrArg (fun u ↦ ExtendedWeylAlgebra.pbwCoeff u α k) hsum
    rw [ExtendedWeylAlgebra.pbwCoeff_finset_sum, ExtendedWeylAlgebra.pbwCoeff_zero,
      Finset.sum_eq_single e] at hpbw
    · exact hpbw
    · exact fun e' he' hne ↦ not_not.mp fun h0 ↦
        hne (hαk.symm.trans ((mem_excessSubmoduleTilde_iff.mp (hf e' he')) α k h0)).symm
    · exact fun hnot ↦ (hnot he).elim
  · exact not_not.mp fun h0 ↦ hαk ((mem_excessSubmoduleTilde_iff.mp (hf e he)) α k h0)

/-- The balanced $\mathbb{C}$-subalgebra $W_{\mathbb{C}}^{\mathrm{bal}} \subseteq W_{\mathbb{C}}$
of excess-$0$ elements. -/
noncomputable def weylBalancedSubalgebra : Subalgebra ℂ WeylComplex where
  __ := intExcessSubmodule 0
  one_mem' := by simpa using adag_pow_mul_a_pow_mem_intExcessSubmodule 0 0
  mul_mem' {u v} hu hv := by simpa using mul_mem_intExcessSubmodule hu hv
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (by simpa using adag_pow_mul_a_pow_mem_intExcessSubmodule 0 0)

theorem weylBalancedSubalgebra_def : (weylBalancedSubalgebra : Set WeylComplex) =
    {w | ∀ i j : ℕ, WeylAlgebra.pbwCoeff w i j ≠ 0 → (i : ℤ) - (j : ℤ) = 0} := by rfl
@[simp, grind =] theorem mem_weylBalancedSubalgebra_iff {w : WeylComplex} :
    w ∈ weylBalancedSubalgebra ↔
      ∀ i j : ℕ, WeylAlgebra.pbwCoeff w i j ≠ 0 → (i : ℤ) - (j : ℤ) = 0 := Iff.rfl
theorem mem_weylBalancedSubalgebra_iff_eq {w : WeylComplex} :
    w ∈ weylBalancedSubalgebra ↔ ∀ i j : ℕ, WeylAlgebra.pbwCoeff w i j ≠ 0 → i = j := by
  simp only [mem_weylBalancedSubalgebra_iff, sub_eq_zero, Int.ofNat_inj]
theorem mem_weylBalancedSubalgebra_iff_toExtendedWeylComplex {w : WeylComplex} :
    w ∈ weylBalancedSubalgebra ↔ toExtendedWeylComplex w ∈ balancedSubalgebraTilde := by
  simpa [balancedSubalgebraTilde_def, excessSubmoduleTilde_def, Int.cast_zero] using
    (toExtendedWeylComplex_mem_excessSubmoduleTilde_iff (e := 0) (w := w)).symm

/-- **Boole's normal-ordering identity** in $\tilde W_{\mathbb{C}}$:
$(x D)^{\underline n} = x^n D^n$. -/
theorem boole_tilde (n : ℕ) :
    Polynomial.aeval (xPow 1 * Dx) (descPochhammer ℂ n) = xPow 1 ^ n * Dx ^ n := by
  have h := ExtendedWeylAlgebra.degenerateDescFactorial_eulerOp_eq_left
    (R := ℂ) (E := ℂ) (φ := AddMonoidHom.id ℂ) (step := (1 : ℂ)) (1 : ℂ) n
  rw [← eulerOpTilde_unfold, eulerOpTilde_def, ← xPow_def, ← Dx_def] at h; simpa using h

/-- **Boole's normal-ordering identity** in $W_{\mathbb{C}}$:
$(a^\dagger a)^{\underline n} = (a^\dagger)^n a^n$. -/
theorem boole_weyl (n : ℕ) :
    Polynomial.aeval (adag * a) (descPochhammer ℂ n) = adag ^ n * a ^ n := by
  apply toExtendedWeylComplex_injective
  rw [← Polynomial.aeval_algHom_apply toExtendedWeylComplex (adag * a) (descPochhammer ℂ n),
    map_mul, toExtendedWeylComplex_adag, toExtendedWeylComplex_a, boole_tilde, map_mul, map_pow,
    map_pow, toExtendedWeylComplex_adag, toExtendedWeylComplex_a]

/-- $W_{\mathbb{C}}^{\mathrm{bal}}$ is singly generated by $a^\dagger a$. -/
theorem weylBalancedSubalgebra_eq_adjoin_adag_a :
    weylBalancedSubalgebra = Algebra.adjoin ℂ ({adag * a} : Set WeylComplex) := by
  refine le_antisymm (fun w hw ↦ ?_) (Algebra.adjoin_le fun z hz ↦ ?_)
  · rw [← WeylAlgebra.sum_pbwCoeff_eq w]
    refine Subalgebra.sum_mem _ fun p hp ↦ Subalgebra.smul_mem _ ?_ _
    have hnz : WeylAlgebra.pbwCoeff w p.1 p.2 ≠ 0 := by
      simpa [WeylAlgebra.pbwCoeffFinsupp_apply] using Finsupp.mem_support_iff.mp hp
    rw [← adag_def, ← a_def, mem_weylBalancedSubalgebra_iff_eq.mp hw p.1 p.2 hnz, ← boole_weyl]
    exact Polynomial.aeval_mem_adjoin_singleton ℂ (adag * a)
  · rw [Set.mem_singleton_iff.mp hz]
    simpa using mul_mem_intExcessSubmodule adag_mem_intExcessSubmodule a_mem_intExcessSubmodule

/-- $W_{\mathbb{C}}^{\mathrm{bal}}$ is singly generated by $a a^\dagger$. -/
theorem weylBalancedSubalgebra_eq_adjoin_a_adag :
    weylBalancedSubalgebra = Algebra.adjoin ℂ ({a * adag} : Set WeylComplex) := by
  rw [weylBalancedSubalgebra_eq_adjoin_adag_a]
  refine le_antisymm (Algebra.adjoin_le fun z hz ↦ ?_) (Algebra.adjoin_le fun z hz ↦ ?_)
  · rw [Set.mem_singleton_iff.mp hz,
      show adag * a = a * adag - 1 from eq_sub_of_add_eq a_mul_adag.symm]
    exact Subalgebra.sub_mem _ (Algebra.subset_adjoin rfl) (Subalgebra.one_mem _)
  · rw [Set.mem_singleton_iff.mp hz, a_mul_adag]
    exact Subalgebra.add_mem _ (Algebra.subset_adjoin rfl) (Subalgebra.one_mem _)

/-- $W_{\mathbb{C}}^{\mathrm{bal}}$ is singly generated by $a^\dagger a + a a^\dagger$. -/
theorem weylBalancedSubalgebra_eq_adjoin_antiComm :
    weylBalancedSubalgebra = Algebra.adjoin ℂ ({adag * a + a * adag} : Set WeylComplex) := by
  rw [weylBalancedSubalgebra_eq_adjoin_adag_a]
  refine le_antisymm (Algebra.adjoin_le fun z hz ↦ ?_) (Algebra.adjoin_le fun z hz ↦ ?_)
  · rw [Set.mem_singleton_iff.mp hz]
    have hmem : (1 / 2 : ℂ) • ((adag * a + a * adag) - 1) ∈
        Algebra.adjoin ℂ ({adag * a + a * adag} : Set WeylComplex) :=
      Subalgebra.smul_mem _
        (Subalgebra.sub_mem _ (Algebra.subset_adjoin rfl) (Subalgebra.one_mem _)) _
    rwa [show (1 / 2 : ℂ) • ((adag * a + a * adag) - 1) = adag * a by
      rw [a_mul_adag, show adag * a + (adag * a + 1) - 1 = (2 : ℂ) • (adag * a) by
        rw [two_smul]; abel, smul_smul]; norm_num] at hmem
  · rw [Set.mem_singleton_iff.mp hz, a_mul_adag]
    exact Subalgebra.add_mem _ (Algebra.subset_adjoin rfl)
      (Subalgebra.add_mem _ (Algebra.subset_adjoin rfl) (Subalgebra.one_mem _))

theorem weylBalancedSubalgebra_mul_comm {u v : WeylComplex}
    (hu : u ∈ weylBalancedSubalgebra) (hv : v ∈ weylBalancedSubalgebra) : u * v = v * u := by
  rw [weylBalancedSubalgebra_eq_adjoin_adag_a, Algebra.adjoin_singleton_eq_range_aeval] at hu hv
  obtain ⟨p, rfl⟩ := hu; obtain ⟨q, rfl⟩ := hv; rw [← map_mul, mul_comm p q, map_mul]

/-- $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$ is singly generated by $x D$. -/
theorem balancedSubalgebraTilde_eq_adjoin :
    balancedSubalgebraTilde = Algebra.adjoin ℂ ({xPow 1 * Dx} : Set ExtendedWeylComplex) := by
  refine le_antisymm (fun w hw ↦ ?_) (Algebra.adjoin_le fun z hz ↦ ?_)
  · rw [← ExtendedWeylAlgebra.sum_pbwCoeff_eq w]
    refine Subalgebra.sum_mem _ fun k _ ↦
      Subalgebra.sum_mem _ fun α hα ↦ Subalgebra.smul_mem _ ?_ _
    have hnz : ExtendedWeylAlgebra.pbwCoeff w α k ≠ 0 := by
      simpa [ExtendedWeylAlgebra.pbwCoeff_def] using Finsupp.mem_support_iff.mp hα
    have hαk : α = (k : ℂ) := sub_eq_zero.mp (mem_balancedSubalgebraTilde_iff.mp hw α k hnz)
    rw [← xPow_def, ← Dx_def, hαk, show xPow (k : ℂ) = xPow 1 ^ k by simp, ← boole_tilde]
    exact Polynomial.aeval_mem_adjoin_singleton ℂ (xPow 1 * Dx)
  · rw [Set.mem_singleton_iff.mp hz, ← eulerOpTilde_def]
    exact eulerOpTilde_mem_balancedSubalgebraTilde

theorem balancedSubalgebraTilde_eq_map :
    balancedSubalgebraTilde = weylBalancedSubalgebra.map toExtendedWeylComplex := by
  rw [balancedSubalgebraTilde_eq_adjoin, weylBalancedSubalgebra_eq_adjoin_adag_a,
    AlgHom.map_adjoin, Set.image_singleton, map_mul, toExtendedWeylComplex_adag,
    toExtendedWeylComplex_a]

theorem balancedSubalgebraTilde_mul_comm {u v : ExtendedWeylComplex}
    (hu : u ∈ balancedSubalgebraTilde) (hv : v ∈ balancedSubalgebraTilde) : u * v = v * u := by
  rcases balancedSubalgebraTilde_eq_map ▸ hu with ⟨u', hu', rfl⟩
  rcases balancedSubalgebraTilde_eq_map ▸ hv with ⟨v', hv', rfl⟩
  rw [← map_mul, weylBalancedSubalgebra_mul_comm hu' hv', map_mul]
end ExcessGrading

/-! ### 4. Tait–Toscano–Viskov and symmetrized identities -/

section TaitToscanoViskovAndSymmetrized

/-- **Tait–Toscano–Viskov identity** in $\tilde W_{\mathbb{C}}$: $(x D x)^n = x^n D^n x^n$. -/
theorem taitToscanoViskov_tilde (n : ℕ) :
    (xPow 1 * Dx * xPow 1) ^ n = xPow 1 ^ n * Dx ^ n * xPow 1 ^ n := by
  have h := ExtendedWeylAlgebra.xPow_mul_D_mul_xPow_pow_eq_symm
    (R := ℂ) (E := ℂ) (φ := AddMonoidHom.id ℂ) (step := (1 : ℂ)) (1 : ℂ) (1 : ℂ) n
  simp only [sub_self, zero_sub, add_sub_cancel_right, ← xPow_def, ← Dx_def, xPow_zero, one_mul,
    mul_one] at h
  calc (xPow 1 * Dx * xPow 1) ^ n
      = xPow 1 ^ n * (xPow (-1) ^ n * (xPow 1 * Dx * xPow 1) ^ n) := by
          rw [← mul_assoc, xPow_pow, xPow_pow, xPow_mul_xPow, mul_one, mul_neg_one,
            add_neg_cancel, xPow_zero, one_mul]
    _ = xPow 1 ^ n * Dx ^ n * xPow 1 ^ n := by rw [h, ← mul_assoc]

/-- **Tait–Toscano–Viskov identity** in $W_{\mathbb{C}}$:
$(a^\dagger a a^\dagger)^n = (a^\dagger)^n a^n (a^\dagger)^n$. -/
theorem taitToscanoViskov_weyl (n : ℕ) : (adag * a * adag) ^ n = adag ^ n * a ^ n * adag ^ n := by
  apply toExtendedWeylComplex_injective
  simp only [map_pow, map_mul, toExtendedWeylComplex_adag, toExtendedWeylComplex_a]
  exact taitToscanoViskov_tilde n

/-- Symmetrized single-annihilator identity in $\tilde W_{\mathbb{C}}$. -/
theorem otherPair_tilde (L R : ℂ) :
    xPow L * Dx * xPow R + xPow R * Dx * xPow L =
      (2 : ℂ) • (xPow ((L + R) / 2) * Dx * xPow ((L + R) / 2)) := by
  have hexp : ∀ A B : ℂ, xPow A * Dx * xPow B = xPow (A + B) * Dx + B • xPow (A + B - 1) :=
    fun A B ↦ by rw [mul_assoc, Dx_mul_xPow, mul_add, ← mul_assoc, xPow_mul_xPow, mul_smul_comm,
      xPow_mul_xPow, add_sub_assoc]
  rw [hexp L R, hexp R L, hexp ((L + R) / 2) ((L + R) / 2),
    show (L + R) / 2 + (L + R) / 2 = L + R by ring, add_comm R L, smul_add, smul_smul,
    show (2 : ℂ) * ((L + R) / 2) = L + R by ring, two_smul, add_smul]
  abel

/-- Symmetrized single-annihilator identity in $W_{\mathbb{C}}$ for $L + R$ even. -/
theorem otherPair_weyl {L R : ℕ} (h : Even (L + R)) :
    adag ^ L * a * adag ^ R + adag ^ R * a * adag ^ L =
      (2 : ℂ) • (adag ^ ((L + R) / 2) * a * adag ^ ((L + R) / 2)) := by
  apply toExtendedWeylComplex_injective; obtain ⟨m, hm⟩ := h
  have hdiv : (((L + R) / 2 : ℕ) : ℂ) = ((L : ℂ) + (R : ℂ)) / 2 := by
    have h2 : (2 : ℂ) * (((L + R) / 2 : ℕ) : ℂ) = (L : ℂ) + (R : ℂ) := by
      exact_mod_cast (by omega : 2 * ((L + R) / 2) = L + R)
    linear_combination h2 / 2
  simp only [map_add, map_smul, map_mul, map_pow, toExtendedWeylComplex_adag,
    toExtendedWeylComplex_a, xPow_pow, mul_one, hdiv]
  exact otherPair_tilde (L : ℂ) (R : ℂ)
end TaitToscanoViskovAndSymmetrized

/-! ### 5. Generalized Boole identities and formal adjoint -/

section MajorLemmaAndAdjoint

/-- First generalized Boole / Toscano–Maier identity (left normal-ordered form). -/
theorem majorrole1a (α : ℂ) (n : ℕ) :
    Polynomial.aeval (xPow 1 * Dx) (degenerateDescPochhammer ℂ α n) =
      xPow α ^ n * (xPow (1 - α) * Dx) ^ n := by
  simpa only [← eulerOpTilde_unfold, eulerOpTilde_def, ← xPow_def, ← Dx_def,
    AddMonoidHom.id_apply] using ExtendedWeylAlgebra.degenerateDescFactorial_eulerOp_eq_left
      (R := ℂ) (E := ℂ) (φ := AddMonoidHom.id ℂ) (step := (1 : ℂ)) α n

/-- First generalized Boole / Toscano–Maier identity (right normal-ordered form). -/
theorem majorrole1b (α : ℂ) (n : ℕ) :
    Polynomial.aeval (xPow 1 * Dx) (degenerateDescPochhammer ℂ α n) =
      (xPow 1 * Dx * xPow α) ^ n * xPow (-α) ^ n := by
  simpa only [← eulerOpTilde_unfold, eulerOpTilde_def, ← xPow_def, ← Dx_def,
    AddMonoidHom.id_apply] using ExtendedWeylAlgebra.degenerateDescFactorial_eulerOp_eq_right
      (R := ℂ) (E := ℂ) (φ := AddMonoidHom.id ℂ) (step := (1 : ℂ)) α n

theorem majorrole2a_conj (α r : ℂ) (n : ℕ) :
    Polynomial.aeval (xPow 1 * Dx + r • 1) (degenerateDescPochhammer ℂ α n) =
      xPow (-r) * (xPow α ^ n * (xPow (1 - α) * Dx) ^ n) * xPow r := by
  rw [← majorrole1a]; symm
  simpa only [← eulerOpTilde_unfold, eulerOpTilde_def, ← xPow_def, AddMonoidHom.id_apply] using
    ExtendedWeylAlgebra.xPow_neg_mul_degenerateDescFactorial_eulerOp_mul_xPow
      (R := ℂ) (E := ℂ) (φ := AddMonoidHom.id ℂ) (step := (1 : ℂ)) r α n

/-- Shifted generalized Boole identity (left form). -/
theorem majorrole2a (α r : ℂ) (n : ℕ) :
    Polynomial.aeval (xPow 1 * Dx + r • 1) (degenerateDescPochhammer ℂ α n) =
      xPow α ^ n * (xPow (1 - α - r) * Dx * xPow r) ^ n := by
  simpa only [← eulerOpTilde_unfold, eulerOpTilde_def, ← xPow_def, ← Dx_def,
    AddMonoidHom.id_apply] using ExtendedWeylAlgebra.degenerateDescFactorial_eulerOp_add_eq_left
      (R := ℂ) (E := ℂ) (φ := AddMonoidHom.id ℂ) (step := (1 : ℂ)) α r n

theorem majorrole2b_conj (α r : ℂ) (n : ℕ) :
    Polynomial.aeval (xPow 1 * Dx + r • 1) (degenerateDescPochhammer ℂ α n) =
      xPow (-r) * ((xPow 1 * Dx * xPow α) ^ n * xPow (-α) ^ n) * xPow r := by
  rw [← majorrole1b]; symm
  simpa only [← eulerOpTilde_unfold, eulerOpTilde_def, ← xPow_def, AddMonoidHom.id_apply] using
    ExtendedWeylAlgebra.xPow_neg_mul_degenerateDescFactorial_eulerOp_mul_xPow
      (R := ℂ) (E := ℂ) (φ := AddMonoidHom.id ℂ) (step := (1 : ℂ)) r α n

/-- Shifted generalized Boole identity (right form). -/
theorem majorrole2b (α r : ℂ) (n : ℕ) :
    Polynomial.aeval (xPow 1 * Dx + r • 1) (degenerateDescPochhammer ℂ α n) =
      (xPow (1 - r) * Dx * xPow (α + r)) ^ n * xPow (-α) ^ n := by
  simpa only [← eulerOpTilde_unfold, eulerOpTilde_def, ← xPow_def, ← Dx_def,
    AddMonoidHom.id_apply] using ExtendedWeylAlgebra.degenerateDescFactorial_eulerOp_add_eq_right
      (R := ℂ) (E := ℂ) (φ := AddMonoidHom.id ℂ) (step := (1 : ℂ)) α r n

/-- Reparametrized Toscano–Maier symmetric identity in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$. -/
theorem powerfulLemma (L R : ℂ) (n : ℕ) :
    xPow (1 - L - R) ^ n * (xPow L * Dx * xPow R) ^ n =
      (xPow (1 - R) * Dx * xPow (1 - L)) ^ n * xPow (L + R - 1) ^ n := by
  simpa [xPow_def, Dx_def] using ExtendedWeylAlgebra.xPow_mul_D_mul_xPow_pow_eq_symm
    (R := ℂ) (E := ℂ) (φ := AddMonoidHom.id ℂ) (step := (1 : ℂ)) L R n

theorem aeval_eulerOpTilde_add_mem_balancedSubalgebraTilde (r : ℂ) (P : Polynomial ℂ) :
    Polynomial.aeval (xPow 1 * Dx + r • 1) P ∈ balancedSubalgebraTilde := by
  have hmem : xPow 1 * Dx + r • 1 ∈ balancedSubalgebraTilde :=
    Subalgebra.add_mem _ (eulerOpTilde_def ▸ eulerOpTilde_mem_balancedSubalgebraTilde)
      (Subalgebra.smul_mem _ (Subalgebra.one_mem _) r)
  exact (Algebra.adjoin_le fun z hz ↦ by rwa [Set.mem_singleton_iff.mp hz])
    (Polynomial.aeval_mem_adjoin_singleton ℂ (xPow 1 * Dx + r • 1))

theorem powerfulLemma_mem_balancedSubalgebraTilde (L R : ℂ) (n : ℕ) :
    xPow (1 - L - R) ^ n * (xPow L * Dx * xPow R) ^ n ∈ balancedSubalgebraTilde := by
  have h := ExtendedWeylAlgebra.xPow_neg_mul_word_pow_mem_balancedSubalgebra
    (R := ℂ) (E := ℂ) (φ := AddMonoidHom.id ℂ) (step := (1 : ℂ)) L R n
  rw [show -(n • (L + R - 1)) = (n : ℂ) * (1 - L - R) by rw [nsmul_eq_mul]; ring,
    ← xPow_def, ← Dx_def, ← xPow_pow] at h; exact h

/-- The formal adjoint anti-automorphism $\tilde W_{\mathbb{C}} \simeq_{\mathbb{C}}
\tilde W_{\mathbb{C}}^{\mathrm{op}}$. -/
noncomputable def adjointTildeAlgEquiv : ExtendedWeylComplex ≃ₐ[ℂ] ExtendedWeylComplexᵐᵒᵖ :=
  ExtendedWeylAlgebra.formalAdjointAlgEquiv ℂ ℂ (AddMonoidHom.id ℂ) 1
/-- The formal adjoint linear involution `*` on $\tilde W_{\mathbb{C}}$. -/
noncomputable def adjointTilde : ExtendedWeylComplex ≃ₗ[ℂ] ExtendedWeylComplex :=
  ExtendedWeylAlgebra.formalAdjoint ℂ ℂ (AddMonoidHom.id ℂ) 1
private theorem adjointTilde_unfold :
    adjointTilde = ExtendedWeylAlgebra.formalAdjoint ℂ ℂ (AddMonoidHom.id ℂ) 1 := by rfl
theorem adjointTilde_def (w : ExtendedWeylComplex) :
    adjointTilde w = MulOpposite.unop (adjointTildeAlgEquiv w) :=
  ExtendedWeylAlgebra.formalAdjoint_def w

@[simp, grind =] theorem adjointTilde_one : adjointTilde 1 = 1 :=
  ExtendedWeylAlgebra.formalAdjoint_one
@[simp, grind =] theorem adjointTilde_mul (u v : ExtendedWeylComplex) :
    adjointTilde (u * v) = adjointTilde v * adjointTilde u :=
  ExtendedWeylAlgebra.formalAdjoint_mul u v
@[simp, grind =] theorem adjointTilde_pow (w : ExtendedWeylComplex) (n : ℕ) :
    adjointTilde (w ^ n) = adjointTilde w ^ n := ExtendedWeylAlgebra.formalAdjoint_pow w n
@[simp, grind =] theorem adjointTilde_adjointTilde (w : ExtendedWeylComplex) :
    adjointTilde (adjointTilde w) = w := ExtendedWeylAlgebra.formalAdjoint_formalAdjoint w
@[simp, grind =] theorem adjointTilde_xPow (α : ℂ) : adjointTilde (xPow α) = xPow α :=
  ExtendedWeylAlgebra.formalAdjoint_xPow α
@[simp, grind =] theorem adjointTilde_Dx : adjointTilde Dx = -Dx :=
  ExtendedWeylAlgebra.formalAdjoint_D
theorem adjointTilde_eulerOpTilde : adjointTilde (xPow 1 * Dx) = -(xPow 1 * Dx) - 1 := by
  simpa only [← adjointTilde_unfold, ← eulerOpTilde_unfold, eulerOpTilde_def,
    AddMonoidHom.id_apply, one_smul] using ExtendedWeylAlgebra.formalAdjoint_eulerOp
      (R := ℂ) (E := ℂ) (φ := AddMonoidHom.id ℂ) (step := (1 : ℂ))
theorem adjointTilde_mem_balancedSubalgebraTilde_iff {w : ExtendedWeylComplex} :
    adjointTilde w ∈ balancedSubalgebraTilde ↔ w ∈ balancedSubalgebraTilde :=
  ExtendedWeylAlgebra.formalAdjoint_mem_balancedSubalgebra_iff

theorem adjointTilde_aeval (w : ExtendedWeylComplex) (P : Polynomial ℂ) :
    adjointTilde (Polynomial.aeval w P) = Polynomial.aeval (adjointTilde w) P := by
  induction P using Polynomial.induction_on' with
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | monomial _ _ => simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, map_smul, adjointTilde_pow]

/-- Formal adjoint action on monomial powers: $[(x^L D x^R)^n]^* = (-1)^n (x^R D x^L)^n$. -/
theorem adjointTilde_xPow_mul_Dx_mul_xPow_pow (L R : ℂ) (n : ℕ) :
    adjointTilde ((xPow L * Dx * xPow R) ^ n) = (-1 : ℂ) ^ n • (xPow R * Dx * xPow L) ^ n := by
  have h := ExtendedWeylAlgebra.formalAdjoint_xPow_mul_D_mul_xPow_pow
    (R := ℂ) (E := ℂ) (φ := AddMonoidHom.id ℂ) (step := (1 : ℂ)) L R n
  change adjointTilde ((xPow L * Dx * xPow R) ^ n) = (-(xPow R * Dx * xPow L)) ^ n at h
  rw [h, ← neg_one_smul ℂ (xPow R * Dx * xPow L), smul_pow]

theorem aeval_neg_degenerateDescPochhammer {A : Type*} [Ring A] [Algebra ℂ A]
    (u : A) (α : ℂ) (n : ℕ) :
    Polynomial.aeval (-u) (degenerateDescPochhammer ℂ α n) =
      (-1 : ℂ) ^ n • Polynomial.aeval u (degenerateDescPochhammer ℂ (-α) n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescPochhammer_succ, map_mul, ih, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, degenerateDescPochhammer_succ,
      map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      show -u - ((n : ℂ) * α) • (1 : A) = (-1 : ℂ) • (u - ((n : ℂ) * (-α)) • (1 : A)) by
        rw [neg_one_smul, mul_neg, neg_smul, sub_neg_eq_add, neg_add, sub_eq_add_neg],
      smul_mul_smul_comm, mul_comm ((-1 : ℂ) ^ n) (-1), ← pow_succ']

theorem adjointTilde_eulerOpTilde_add (r : ℂ) :
    adjointTilde (xPow 1 * Dx + r • 1) = -(xPow 1 * Dx + (1 - r) • 1) := by
  rw [map_add, map_smul, adjointTilde_eulerOpTilde, adjointTilde_one, sub_smul, one_smul]; abel

theorem adjointTilde_aeval_degenerateDescPochhammer (α r : ℂ) (n : ℕ) :
    adjointTilde (Polynomial.aeval (xPow 1 * Dx + r • 1) (degenerateDescPochhammer ℂ α n)) =
      (-1 : ℂ) ^ n •
        Polynomial.aeval (xPow 1 * Dx + (1 - r) • 1) (degenerateDescPochhammer ℂ (-α) n) := by
  rw [adjointTilde_aeval, adjointTilde_eulerOpTilde_add, aeval_neg_degenerateDescPochhammer]

/-- `adjointTilde` maps the RHS of `majorrole2a` to $(-1)^n$ times the RHS of `majorrole2b`. -/
theorem adjointTilde_majorrole2a_rhs (α r : ℂ) (n : ℕ) :
    adjointTilde (xPow α ^ n * (xPow (1 - α - r) * Dx * xPow r) ^ n) =
      (-1 : ℂ) ^ n •
        ((xPow (1 - (1 - r)) * Dx * xPow (-α + (1 - r))) ^ n * xPow (-(-α)) ^ n) := by
  rw [adjointTilde_mul, adjointTilde_xPow_mul_Dx_mul_xPow_pow, adjointTilde_pow,
    adjointTilde_xPow, smul_mul_assoc, neg_neg, show 1 - (1 - r) = r by ring,
    show -α + (1 - r) = 1 - α - r by ring]

/-- `adjointTilde` maps the RHS of `majorrole2b` to $(-1)^n$ times the RHS of `majorrole2a`. -/
theorem adjointTilde_majorrole2b_rhs (α r : ℂ) (n : ℕ) :
    adjointTilde ((xPow (1 - r) * Dx * xPow (α + r)) ^ n * xPow (-α) ^ n) =
      (-1 : ℂ) ^ n •
        (xPow (-α) ^ n * (xPow (1 - (-α) - (1 - r)) * Dx * xPow (1 - r)) ^ n) := by
  rw [adjointTilde_mul, adjointTilde_pow, adjointTilde_xPow,
    adjointTilde_xPow_mul_Dx_mul_xPow_pow, mul_smul_comm, show 1 - (-α) - (1 - r) = α + r by ring]

/-- `adjointTilde` maps the LHS of `powerfulLemma` to $(-1)^n$ times its RHS at $(1-L, 1-R)$. -/
theorem adjointTilde_powerfulLemma_lhs (L R : ℂ) (n : ℕ) :
    adjointTilde (xPow (1 - L - R) ^ n * (xPow L * Dx * xPow R) ^ n) =
      (-1 : ℂ) ^ n • ((xPow (1 - (1 - R)) * Dx * xPow (1 - (1 - L))) ^ n *
        xPow ((1 - L) + (1 - R) - 1) ^ n) := by
  rw [adjointTilde_mul, adjointTilde_xPow_mul_Dx_mul_xPow_pow, adjointTilde_pow,
    adjointTilde_xPow, smul_mul_assoc, show 1 - (1 - R) = R by ring, show 1 - (1 - L) = L by ring,
    show (1 - L) + (1 - R) - 1 = 1 - L - R by ring]

/-- `adjointTilde` maps the RHS of `powerfulLemma` to $(-1)^n$ times its LHS at $(1-L, 1-R)$. -/
theorem adjointTilde_powerfulLemma_rhs (L R : ℂ) (n : ℕ) :
    adjointTilde ((xPow (1 - R) * Dx * xPow (1 - L)) ^ n * xPow (L + R - 1) ^ n) =
      (-1 : ℂ) ^ n •
        (xPow (1 - (1 - L) - (1 - R)) ^ n * (xPow (1 - L) * Dx * xPow (1 - R)) ^ n) := by
  rw [adjointTilde_mul, adjointTilde_pow, adjointTilde_xPow,
    adjointTilde_xPow_mul_Dx_mul_xPow_pow, mul_smul_comm,
    show 1 - (1 - L) - (1 - R) = L + R - 1 by ring]

/-- Self-adjointness of `powerfulLemma` under `adjointTilde`. -/
theorem adjointTilde_powerfulLemma_equiv (L R : ℂ) (n : ℕ) :
    (adjointTilde (xPow (1 - L - R) ^ n * (xPow L * Dx * xPow R) ^ n) =
        adjointTilde ((xPow (1 - R) * Dx * xPow (1 - L)) ^ n * xPow (L + R - 1) ^ n)) ↔
      (xPow (1 - (1 - L) - (1 - R)) ^ n * (xPow (1 - L) * Dx * xPow (1 - R)) ^ n =
        (xPow (1 - (1 - R)) * Dx * xPow (1 - (1 - L))) ^ n *
          xPow ((1 - L) + (1 - R) - 1) ^ n) := by
  rw [adjointTilde_powerfulLemma_lhs, adjointTilde_powerfulLemma_rhs]
  have hunit : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  exact ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hunit] using
      (congrArg (fun w ↦ ((-1 : ℂ) ^ n)⁻¹ • w) h).symm, fun h ↦ by rw [h]⟩

theorem adjointTilde_toExtendedWeylComplex (w : WeylComplex) :
    adjointTilde (toExtendedWeylComplex w) =
      toExtendedWeylComplex (MulOpposite.unop (WeylAlgebra.transposeAlgEquiv ℂ Unit w)) :=
  ExtendedWeylAlgebra.formalAdjoint_toExtendedWeyl
    (R := ℂ) (E := ℂ) (φ := AddMonoidHom.id ℂ) (step := (1 : ℂ)) rfl w
end MajorLemmaAndAdjoint

/-! ### 6. Non-vacuity and separation witnesses -/

/-- Non-vacuity and separation witnesses for $W_{\mathbb{C}}$, $\tilde W_{\mathbb{C}}$, and
the balanced subalgebras. -/
theorem exists_weylComplex_witness :
    a * adag ≠ adag * a ∧ xPow (1 / 2 : ℂ) ≠ 0 ∧
      xPow (1 / 2 : ℂ) ∉ balancedSubalgebraTilde ∧
      xPow (1 / 2 : ℂ) ∉ Set.range toExtendedWeylComplex ∧
      DeformedWeylAlgebra.U ℂ 2 * DeformedWeylAlgebra.V ℂ 2 ≠
        DeformedWeylAlgebra.V ℂ 2 * DeformedWeylAlgebra.U ℂ 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, ?_, fun h ↦ ?_⟩
  · have hc := congrArg (fun w ↦ WeylAlgebra.pbwCoeff w 0 0) (by
      rw [← a_mul_adag_sub, h, sub_self] : (1 : WeylComplex) = 0)
    simp only [← map_one (algebraMap ℂ WeylComplex), WeylAlgebra.pbwCoeff_algebraMap,
      WeylAlgebra.pbwCoeff_zero] at hc; norm_num at hc
  · have hc := congrArg (fun w ↦ ExtendedWeylAlgebra.pbwCoeff w (1 / 2 : ℂ) 0) h
    rw [xPow_def, ExtendedWeylAlgebra.pbwCoeff_xPow, ExtendedWeylAlgebra.pbwCoeff_zero] at hc
    norm_num at hc
  · have hc := mem_balancedSubalgebraTilde_iff.mp h (1 / 2 : ℂ) 0 (by
      rw [xPow_def, ExtendedWeylAlgebra.pbwCoeff_xPow]; norm_num); norm_num at hc
  · rintro ⟨w, hw⟩
    have h0 := congrArg (fun u ↦ ExtendedWeylAlgebra.pbwCoeff u (1 / 2 : ℂ) 0) hw
    rw [pbwCoeff_toExtendedWeylComplex_eq_zero w (fun i heq ↦ by
      have h2 : 2 * i = 1 := by exact_mod_cast (by rw [← heq]; norm_num : (2 : ℂ) * (i : ℂ) = 1)
      omega) 0, xPow_def, ExtendedWeylAlgebra.pbwCoeff_xPow] at h0; norm_num at h0
  · have h1 := congrArg (deformedToWeylComplex 2) (by
      rw [← DeformedWeylAlgebra.U_mul_V_sub, h, sub_self] : (DeformedWeylAlgebra.V ℂ 2) ^ 2 = 0)
    rw [map_pow, deformedToWeylComplex_V, map_zero] at h1
    have hc := congrArg (fun w ↦ WeylAlgebra.pbwCoeff w 2 0) h1
    rw [show adag ^ 2 = WeylAlgebra.X ℂ () ^ 2 * WeylAlgebra.D ℂ () ^ 0 by simp [adag_def],
      WeylAlgebra.pbwCoeff_X_pow_mul_D_pow, WeylAlgebra.pbwCoeff_zero] at hc; norm_num at hc

end Papers.arxiv_2308_10332
