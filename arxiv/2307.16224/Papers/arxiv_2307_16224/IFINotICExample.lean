module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey R. Chekhlov, Peter V. Danchev, "On
   Abelian Groups Having Isomorphic Proper Strongly Invariant Subgroups", arXiv:2307.16224v1,
   https://arxiv.org/abs/2307.16224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2307_16224.Defs

/-!
# An IFI-Group That Is Not an IC-Group

This module constructs an explicit torsion-free abelian group `quadNegTwoSubring` of rational rank
$2$ which is a strongly IFI-group (hence an IFI-group) but not an IC-group, formalizing
Theorem 2.9 in Section 2 of Chekhlov and Danchev (`arXiv:2307.16224v1`, citing Chekhlov and
Danchev, *J. Commut. Algebra* 15(4), 2023).

Specifically, working inside $\mathbb{Q}(\sqrt{-2})$ with $\pi = 3 + 2\sqrt{-2}$ of norm $17$, the
localized ring $G = \mathbb{Z}[\sqrt{-2}][\pi^{-1}]$ satisfies:
- $\mathrm{End}(G) = G$, and since $\mathbb{Z}[\sqrt{-2}]$ is norm-Euclidean, every non-zero
  $\mathrm{End}(G)$-invariant subgroup is principal $\gamma G \simeq^+ G$, so $G$ is strongly IFI;
- $\mathrm{Aut}(G) = \{\pm \pi^k \mid k \in \mathbb{Z}\}$, so
  $C = (\mathbb{Z} + 2\mathbb{Z}[\sqrt{-2}])[\pi^{-1}]$ is a proper non-zero characteristic
  subgroup with $\mathrm{End}(C) = C$ containing no square root of $-2$, hence $C \not\simeq^+ G
  \simeq^+ 2G$ and $G$ is not an IC-group.

## Main declarations

- `QuadNegTwo`: the quadratic field $\mathbb{Q}(\sqrt{-2})$ realized on $\mathbb{Q} \times
  \mathbb{Q}$.
- `quadNegTwoSubring`: the localized ring $G = \mathbb{Z}[\sqrt{-2}][\pi^{-1}] \le
  \mathbb{Q}(\sqrt{-2})$.
- `isStronglyIFI_quadNegTwoSubring`: `quadNegTwoSubring` is a strongly IFI-group (and hence an
  IFI-group).
- `not_isIC_quadNegTwoSubring`: `quadNegTwoSubring` is not an IC-group.
- `exists_isIFI_and_not_isIC`: existence of an IFI-group that is not an IC-group.

## Source correspondence

- `main.tex` (`arXiv:2307.16224v1`):
  - Section 2, Theorem 2.9 (`main.tex:327-328`): `exists_isIFI_and_not_isIC`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_16224

section QuadNegTwoAlgebra

/-- Elements of $\mathbb{Q}(\sqrt{-2})$ represented as pairs `⟨re, im⟩` meaning
`re + im * √(-2)`. -/
@[ext]
structure QuadNegTwo where
  /-- The rational part. -/
  re : ℚ
  /-- The $\sqrt{-2}$-coefficient. -/
  im : ℚ

namespace QuadNegTwo

instance : Zero QuadNegTwo := ⟨⟨0, 0⟩⟩
instance : One QuadNegTwo := ⟨⟨1, 0⟩⟩
instance : Add QuadNegTwo := ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg QuadNegTwo := ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩
instance : Sub QuadNegTwo := ⟨fun x y ↦ ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul QuadNegTwo :=
  ⟨fun x y ↦ ⟨x.re * y.re - 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : SMul ℕ QuadNegTwo := ⟨fun n x ↦ ⟨n * x.re, n * x.im⟩⟩
instance : SMul ℤ QuadNegTwo := ⟨fun k x ↦ ⟨k * x.re, k * x.im⟩⟩
instance : NatCast QuadNegTwo := ⟨fun n ↦ ⟨n, 0⟩⟩
instance : IntCast QuadNegTwo := ⟨fun k ↦ ⟨k, 0⟩⟩

@[simp] lemma zero_re : (0 : QuadNegTwo).re = 0 := rfl
@[simp] lemma zero_im : (0 : QuadNegTwo).im = 0 := rfl
@[simp] lemma one_re : (1 : QuadNegTwo).re = 1 := rfl
@[simp] lemma one_im : (1 : QuadNegTwo).im = 0 := rfl
@[simp] lemma add_re (x y : QuadNegTwo) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : QuadNegTwo) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : QuadNegTwo) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : QuadNegTwo) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : QuadNegTwo) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : QuadNegTwo) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : QuadNegTwo) : (x * y).re = x.re * y.re - 2 * x.im * y.im := rfl
@[simp] lemma mul_im (x y : QuadNegTwo) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] lemma nsmul_re (n : ℕ) (x : QuadNegTwo) : (n • x).re = n * x.re := rfl
@[simp] lemma nsmul_im (n : ℕ) (x : QuadNegTwo) : (n • x).im = n * x.im := rfl
@[simp] lemma zsmul_re (k : ℤ) (x : QuadNegTwo) : (k • x).re = k * x.re := rfl
@[simp] lemma zsmul_im (k : ℤ) (x : QuadNegTwo) : (k • x).im = k * x.im := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : QuadNegTwo).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : QuadNegTwo).im = 0 := rfl
@[simp] lemma intCast_re (k : ℤ) : (k : QuadNegTwo).re = k := rfl
@[simp] lemma intCast_im (k : ℤ) : (k : QuadNegTwo).im = 0 := rfl

instance : CommRing QuadNegTwo where
  natCast := Nat.cast
  intCast := Int.cast
  nsmul n x := n • x
  zsmul k x := k • x
  add_assoc a b c := by ext <;> simp only [add_re, add_im] <;> ring
  zero_add a := by ext <;> simp only [add_re, add_im, zero_re, zero_im] <;> ring
  add_zero a := by ext <;> simp only [add_re, add_im, zero_re, zero_im] <;> ring
  nsmul_zero x := by ext <;> simp
  nsmul_succ n x := by
    ext
    · change ((n + 1 : ℕ) : ℚ) * x.re = (n : ℚ) * x.re + x.re
      push_cast; ring
    · change ((n + 1 : ℕ) : ℚ) * x.im = (n : ℚ) * x.im + x.im
      push_cast; ring
  zsmul_zero' x := by ext <;> simp
  zsmul_succ' n x := by
    ext
    · change ((n.succ : ℤ) : ℚ) * x.re = ((n : ℤ) : ℚ) * x.re + x.re
      push_cast; ring
    · change ((n.succ : ℤ) : ℚ) * x.im = ((n : ℤ) : ℚ) * x.im + x.im
      push_cast; ring
  zsmul_neg' n x := by
    ext
    · change ((Int.negSucc n : ℤ) : ℚ) * x.re = -(((n + 1 : ℤ) : ℚ) * x.re)
      push_cast; ring
    · change ((Int.negSucc n : ℤ) : ℚ) * x.im = -(((n + 1 : ℤ) : ℚ) * x.im)
      push_cast; ring
  neg_add_cancel a := by
    ext <;> simp only [add_re, add_im, neg_re, neg_im, zero_re, zero_im] <;> ring
  sub_eq_add_neg a b := by
    ext <;> simp only [sub_re, sub_im, add_re, add_im, neg_re, neg_im] <;> ring
  add_comm a b := by ext <;> simp only [add_re, add_im] <;> ring
  left_distrib a b c := by ext <;> simp only [mul_re, mul_im, add_re, add_im] <;> ring
  right_distrib a b c := by ext <;> simp only [mul_re, mul_im, add_re, add_im] <;> ring
  zero_mul a := by ext <;> simp only [mul_re, mul_im, zero_re, zero_im] <;> ring
  mul_zero a := by ext <;> simp only [mul_re, mul_im, zero_re, zero_im] <;> ring
  mul_assoc a b c := by ext <;> simp only [mul_re, mul_im] <;> ring
  one_mul a := by ext <;> simp only [mul_re, mul_im, one_re, one_im] <;> ring
  mul_one a := by ext <;> simp only [mul_re, mul_im, one_re, one_im] <;> ring
  mul_comm a b := by ext <;> simp only [mul_re, mul_im] <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by
    ext
    · change ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1; push_cast; ring
    · simp only [natCast_im, add_im, one_im, add_zero]
  intCast_ofNat n := by ext <;> rfl
  intCast_negSucc n := by
    ext
    · change ((Int.negSucc n : ℤ) : ℚ) = -((n + 1 : ℕ) : ℚ); push_cast; ring
    · simp only [intCast_im, neg_im, natCast_im, neg_zero]

@[simp]
lemma ofNat_re (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : QuadNegTwo).re = n := rfl

@[simp]
lemma ofNat_im (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : QuadNegTwo).im = 0 := rfl

instance : Nontrivial QuadNegTwo :=
  ⟨⟨0, 1, by intro h; have := congrArg re h; norm_num at this⟩⟩

instance : IsAddTorsionFree QuadNegTwo where
  eq_of_nsmul_eq_nsmul_of_addCommute {n} hn a b _ hab := by
    have hre := congrArg re hab
    have him := congrArg im hab
    simp only [nsmul_re, nsmul_im] at hre him
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    ext
    · exact mul_left_cancel₀ hn0 hre
    · exact mul_left_cancel₀ hn0 him

/-- Rational norm $N(a + b\sqrt{-2}) = a^2 + 2b^2$. -/
def norm (x : QuadNegTwo) : ℚ := x.re ^ 2 + 2 * x.im ^ 2

/-- Conjugation $a + b\sqrt{-2} \mapsto a - b\sqrt{-2}$ in `QuadNegTwo`. -/
@[expose] def conj (x : QuadNegTwo) : QuadNegTwo := ⟨x.re, -x.im⟩

@[simp] lemma conj_re (x : QuadNegTwo) : x.conj.re = x.re := rfl
@[simp] lemma conj_im (x : QuadNegTwo) : x.conj.im = -x.im := rfl

lemma conj_add (x y : QuadNegTwo) : (x + y).conj = x.conj + y.conj := by
  ext
  · simp
  · simp; ring

lemma conj_mul (x y : QuadNegTwo) : (x * y).conj = x.conj * y.conj := by
  ext
  · simp
  · simp; ring

lemma mul_conj (x : QuadNegTwo) : x * x.conj = ⟨x.norm, 0⟩ := by
  ext <;> simp [norm] <;> ring

lemma norm_nonneg (x : QuadNegTwo) : 0 ≤ x.norm := by
  dsimp [norm]
  positivity

lemma norm_eq_zero_iff (x : QuadNegTwo) : x.norm = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [norm]⟩
  have h1 : x.re ^ 2 ≤ 0 := by
    have h2 : 0 ≤ 2 * x.im ^ 2 := by positivity
    linarith [show x.re ^ 2 + 2 * x.im ^ 2 = 0 from h]
  have hre : x.re = 0 := sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
  have him2 : 2 * x.im ^ 2 = 0 := by
    have h0 : x.re ^ 2 + 2 * x.im ^ 2 = 0 := h
    rw [hre] at h0
    linarith
  have him : x.im = 0 := sq_eq_zero_iff.mp (by linarith)
  ext <;> simp [hre, him]

lemma norm_mul (x y : QuadNegTwo) : (x * y).norm = x.norm * y.norm := by
  simp only [norm, mul_re, mul_im]
  ring

instance : NoZeroDivisors QuadNegTwo where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have hn : a.norm * b.norm = 0 := by
      rw [← QuadNegTwo.norm_mul, hab, (norm_eq_zero_iff 0).mpr rfl]
    rcases mul_eq_zero.mp hn with ha | hb
    · exact Or.inl ((norm_eq_zero_iff a).mp ha)
    · exact Or.inr ((norm_eq_zero_iff b).mp hb)

/-- Rational inverse $x^{-1} = \overline{x} / N(x)$ for `x : QuadNegTwo`. -/
def ratInv (x : QuadNegTwo) : QuadNegTwo :=
  ⟨x.re / x.norm, -x.im / x.norm⟩

lemma mul_ratInv {x : QuadNegTwo} (hx : x ≠ 0) : x * x.ratInv = 1 := by
  have hn : x.norm ≠ 0 := fun h ↦ hx ((norm_eq_zero_iff x).mp h)
  have hnorm' : x.re ^ 2 + 2 * x.im ^ 2 ≠ 0 := hn
  ext
  · simp only [ratInv, mul_re, one_re, norm]
    field_simp [hnorm']
    ring
  · simp only [ratInv, mul_im, one_im]
    field_simp [hnorm']
    ring

/-- The subring $\mathbb{Z}[\sqrt{-2}] \le \mathbb{Q}(\sqrt{-2})$. -/
@[expose] def intSubring : Subring QuadNegTwo where
  carrier := {x : QuadNegTwo | ∃ a b : ℤ, x = ⟨a, b⟩}
  mul_mem' := by
    rintro x y ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ * a₂ - 2 * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
    ext <;> simp
  one_mem' := ⟨1, 0, by ext <;> simp⟩
  add_mem' := by
    rintro x y ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, by ext <;> simp⟩
  zero_mem' := ⟨0, 0, by ext <;> simp⟩
  neg_mem' := by
    rintro x ⟨a, b, rfl⟩
    exact ⟨-a, -b, by ext <;> simp⟩

lemma mem_intSubring_iff {x : QuadNegTwo} :
    x ∈ intSubring ↔ ∃ a b : ℤ, x = ⟨a, b⟩ :=
  Iff.rfl

/-- Chosen integer real part for `x ∈ intSubring`. -/
def intRe (x : intSubring) : ℤ := x.1.re.num

/-- Chosen integer $\sqrt{-2}$-part for `x ∈ intSubring`. -/
def intIm (x : intSubring) : ℤ := x.1.im.num

lemma coe_intRe_intIm (x : intSubring) : (x : QuadNegTwo) = ⟨intRe x, intIm x⟩ := by
  rcases x.2 with ⟨a, b, hx⟩
  have hre : (x : QuadNegTwo).re = a := congrArg re hx
  have him : (x : QuadNegTwo).im = b := congrArg im hx
  ext
  · change (x : QuadNegTwo).re = (intRe x : ℚ)
    rw [hre, intRe, hre, Rat.num_intCast]
  · change (x : QuadNegTwo).im = (intIm x : ℚ)
    rw [him, intIm, him, Rat.num_intCast]

private lemma intRe_zero : intRe 0 = 0 := rfl
private lemma intIm_zero : intIm 0 = 0 := rfl
private lemma intRe_one : intRe 1 = 1 := rfl
private lemma intIm_one : intIm 1 = 0 := rfl

private lemma intRe_neg_one : intRe (-1) = -1 := by
  change ((-1 : ℚ)).num = -1
  norm_num

private lemma intIm_neg_one : intIm (-1) = 0 := rfl

/-- Integer norm $N(x) \in \mathbb{N}$ for $x \in \mathbb{Z}[\sqrt{-2}]$. -/
def intNorm (x : intSubring) : ℕ := (intRe x ^ 2 + 2 * intIm x ^ 2).natAbs

lemma intNorm_cast (x : intSubring) : (intNorm x : ℚ) = (x : QuadNegTwo).norm := by
  have hnn : 0 ≤ intRe x ^ 2 + 2 * intIm x ^ 2 := by positivity
  have h1 : (intNorm x : ℤ) = intRe x ^ 2 + 2 * intIm x ^ 2 := Int.natAbs_of_nonneg hnn
  have h2 : ((x : QuadNegTwo).norm) = (intRe x : ℚ) ^ 2 + 2 * (intIm x : ℚ) ^ 2 := by
    have hc := coe_intRe_intIm x
    simp only [norm]
    rw [hc]
  rw [h2, ← Int.cast_natCast (R := ℚ) (intNorm x), h1]
  push_cast
  ring

lemma intNorm_eq_zero_iff (x : intSubring) : intNorm x = 0 ↔ x = 0 := by
  have h1 : (intNorm x : ℚ) = 0 ↔ intNorm x = 0 := Nat.cast_eq_zero
  rw [← h1, intNorm_cast, norm_eq_zero_iff]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

lemma intNorm_mul (x y : intSubring) : intNorm (x * y) = intNorm x * intNorm y := by
  apply @Nat.cast_injective ℚ
  push_cast
  rw [intNorm_cast, intNorm_cast, intNorm_cast, Subring.coe_mul, QuadNegTwo.norm_mul]

/-- The element $\pi = 3 + 2\sqrt{-2} \in \mathbb{Z}[\sqrt{-2}]$ of norm $17$. -/
@[expose] def pi : intSubring := ⟨⟨3, 2⟩, ⟨3, 2, rfl⟩⟩

/-- The conjugate element $\bar{\pi} = 3 - 2\sqrt{-2} \in \mathbb{Z}[\sqrt{-2}]$. -/
@[expose] def piBar : intSubring := ⟨⟨3, -2⟩, ⟨3, -2, rfl⟩⟩

private lemma intRe_pi : intRe pi = 3 := rfl
private lemma intIm_pi : intIm pi = 2 := rfl
private lemma intRe_piBar : intRe piBar = 3 := rfl
private lemma intIm_piBar : intIm piBar = -2 := rfl

lemma coe_pi : (pi : QuadNegTwo) = ⟨3, 2⟩ := rfl
lemma coe_piBar : (piBar : QuadNegTwo) = ⟨3, -2⟩ := rfl

lemma pi_ne_zero : (pi : QuadNegTwo) ≠ 0 := by
  intro h; have := congrArg re h; simp [coe_pi] at this

lemma piBar_ne_zero : (piBar : QuadNegTwo) ≠ 0 := by
  intro h; have := congrArg re h; simp [coe_piBar] at this

lemma pi_mul_piBar : (pi : QuadNegTwo) * (piBar : QuadNegTwo) = (17 : QuadNegTwo) := by
  rw [show (17 : QuadNegTwo) = ⟨17, 0⟩ from rfl]
  ext <;> simp [coe_pi, coe_piBar] <;> norm_num

lemma intNorm_pi : intNorm pi = 17 := by
  apply @Nat.cast_injective ℚ
  rw [intNorm_cast, coe_pi]
  simp [norm]
  norm_num

lemma intNorm_piBar : intNorm piBar = 17 := by
  apply @Nat.cast_injective ℚ
  rw [intNorm_cast, coe_piBar]
  simp [norm]
  norm_num

lemma intNorm_pi_pow (m : ℕ) : intNorm (pi ^ m) = 17 ^ m := by
  induction m with
  | zero =>
    apply @Nat.cast_injective ℚ
    rw [pow_zero, intNorm_cast]
    simp [norm]
  | succ m ih =>
    rw [pow_succ', intNorm_mul, intNorm_pi, ih, pow_succ']

/-- Inverse of $\pi$ in $\mathbb{Q}(\sqrt{-2})$: $\pi^{-1} = (3 - 2\sqrt{-2})/17$. -/
def piInv : QuadNegTwo := ⟨3 / 17, -2 / 17⟩

lemma pi_mul_piInv : (pi : QuadNegTwo) * piInv = 1 := by
  ext <;> simp [coe_pi, piInv] <;> norm_num

lemma piBar_mul_conj_piInv : (piBar : QuadNegTwo) * piInv.conj = 1 := by
  ext <;> simp [coe_piBar, piInv] <;> norm_num

/-- Ring homomorphism $\chi : \mathbb{Z}[\sqrt{-2}] \to \mathbb{Z}/17\mathbb{Z}$ sending
$a + b\sqrt{-2} \mapsto a + 7b \bmod 17$. -/
def chiMod17 : intSubring →+* ZMod 17 where
  toFun x := (intRe x + 7 * intIm x : ZMod 17)
  map_one' := by simp [intRe_one, intIm_one]
  map_mul' x y := by
    have hxy := coe_intRe_intIm (x * y)
    have hx := coe_intRe_intIm x
    have hy := coe_intRe_intIm y
    have hmul : ((x * y : intSubring) : QuadNegTwo) = (x : QuadNegTwo) * (y : QuadNegTwo) := rfl
    rw [hmul, hx, hy] at hxy
    have hre : intRe (x * y) = intRe x * intRe y - 2 * intIm x * intIm y := by
      have h0 := congrArg re hxy
      simp only [mul_re] at h0
      exact_mod_cast h0.symm
    have him : intIm (x * y) = intRe x * intIm y + intIm x * intRe y := by
      have h0 := congrArg im hxy
      simp only [mul_im] at h0
      exact_mod_cast h0.symm
    rw [hre, him]
    push_cast
    have h49 : ((49 : ℤ) : ZMod 17) = (-2 : ℤ) := by decide
    calc ((intRe x : ZMod 17) * intRe y - 2 * intIm x * intIm y) +
          7 * (intRe x * intIm y + intIm x * intRe y)
        = intRe x * intRe y + 7 * (intRe x * intIm y + intIm x * intRe y) +
            (-2 : ℤ) * (intIm x * intIm y) := by push_cast; ring
      _ = intRe x * intRe y + 7 * (intRe x * intIm y + intIm x * intRe y) +
            (49 : ℤ) * (intIm x * intIm y) := by rw [← h49]
      _ = (intRe x + 7 * intIm x) * (intRe y + 7 * intIm y) := by push_cast; ring
  map_zero' := by simp [intRe_zero, intIm_zero]
  map_add' x y := by
    have hxy := coe_intRe_intIm (x + y)
    have hx := coe_intRe_intIm x
    have hy := coe_intRe_intIm y
    have hadd : ((x + y : intSubring) : QuadNegTwo) = (x : QuadNegTwo) + (y : QuadNegTwo) := rfl
    rw [hadd, hx, hy] at hxy
    have hre : intRe (x + y) = intRe x + intRe y := by
      have h0 := congrArg re hxy
      simp only [add_re] at h0
      exact_mod_cast h0.symm
    have him : intIm (x + y) = intIm x + intIm y := by
      have h0 := congrArg im hxy
      simp only [add_im] at h0
      exact_mod_cast h0.symm
    rw [hre, him]
    push_cast
    ring

/-- Conjugate ring homomorphism $\bar{\chi} : \mathbb{Z}[\sqrt{-2}] \to \mathbb{Z}/17\mathbb{Z}$
sending $a + b\sqrt{-2} \mapsto a - 7b \bmod 17$. -/
def chiBarMod17 : intSubring →+* ZMod 17 where
  toFun x := (intRe x - 7 * intIm x : ZMod 17)
  map_one' := by simp [intRe_one, intIm_one]
  map_mul' x y := by
    have hxy := coe_intRe_intIm (x * y)
    have hx := coe_intRe_intIm x
    have hy := coe_intRe_intIm y
    have hmul : ((x * y : intSubring) : QuadNegTwo) = (x : QuadNegTwo) * (y : QuadNegTwo) := rfl
    rw [hmul, hx, hy] at hxy
    have hre : intRe (x * y) = intRe x * intRe y - 2 * intIm x * intIm y := by
      have h0 := congrArg re hxy
      simp only [mul_re] at h0
      exact_mod_cast h0.symm
    have him : intIm (x * y) = intRe x * intIm y + intIm x * intRe y := by
      have h0 := congrArg im hxy
      simp only [mul_im] at h0
      exact_mod_cast h0.symm
    rw [hre, him]
    push_cast
    have h49 : ((49 : ℤ) : ZMod 17) = (-2 : ℤ) := by decide
    calc ((intRe x : ZMod 17) * intRe y - 2 * intIm x * intIm y) -
          7 * (intRe x * intIm y + intIm x * intRe y)
        = intRe x * intRe y - 7 * (intRe x * intIm y + intIm x * intRe y) +
            (-2 : ℤ) * (intIm x * intIm y) := by push_cast; ring
      _ = intRe x * intRe y - 7 * (intRe x * intIm y + intIm x * intRe y) +
            (49 : ℤ) * (intIm x * intIm y) := by rw [← h49]
      _ = (intRe x - 7 * intIm x) * (intRe y - 7 * intIm y) := by push_cast; ring
  map_zero' := by simp [intRe_zero, intIm_zero]
  map_add' x y := by
    have hxy := coe_intRe_intIm (x + y)
    have hx := coe_intRe_intIm x
    have hy := coe_intRe_intIm y
    have hadd : ((x + y : intSubring) : QuadNegTwo) = (x : QuadNegTwo) + (y : QuadNegTwo) := rfl
    rw [hadd, hx, hy] at hxy
    have hre : intRe (x + y) = intRe x + intRe y := by
      have h0 := congrArg re hxy
      simp only [add_re] at h0
      exact_mod_cast h0.symm
    have him : intIm (x + y) = intIm x + intIm y := by
      have h0 := congrArg im hxy
      simp only [add_im] at h0
      exact_mod_cast h0.symm
    rw [hre, him]
    push_cast
    ring

lemma chiMod17_pi : chiMod17 pi = 0 := by
  change ((intRe pi + 7 * intIm pi : ℤ) : ZMod 17) = 0
  rw [intRe_pi, intIm_pi]
  decide

lemma chiBarMod17_pi : chiBarMod17 pi = (6 : ZMod 17) := by
  change ((intRe pi - 7 * intIm pi : ℤ) : ZMod 17) = 6
  rw [intRe_pi, intIm_pi]
  decide

lemma chiBarMod17_piBar : chiBarMod17 piBar = 0 := by
  change ((intRe piBar - 7 * intIm piBar : ℤ) : ZMod 17) = 0
  rw [intRe_piBar, intIm_piBar]
  decide

lemma pi_dvd_of_chiMod17_eq_zero {x : intSubring} (hx : chiMod17 x = 0) :
    ∃ y : intSubring, x = pi * y := by
  have hx' : ((intRe x + 7 * intIm x : ℤ) : ZMod 17) = 0 := by
    simpa [chiMod17] using hx
  have hdvd : ((17 : ℕ) : ℤ) ∣ intRe x + 7 * intIm x :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (intRe x + 7 * intIm x) 17).mp hx'
  rcases hdvd with ⟨m, hm⟩
  let y : intSubring := ⟨⟨((-intIm x + 3 * m : ℤ) : ℚ), ((intIm x - 2 * m : ℤ) : ℚ)⟩,
    ⟨-intIm x + 3 * m, intIm x - 2 * m, rfl⟩⟩
  refine ⟨y, Subtype.ext ?_⟩
  rw [coe_intRe_intIm x]
  have hre : (intRe x : ℚ) = -7 * (intIm x : ℚ) + 17 * (m : ℚ) := by
    norm_num at hm
    have hm' : intRe x = -7 * intIm x + 17 * m := by linarith
    exact_mod_cast hm'
  change ({ re := (intRe x : ℚ), im := (intIm x : ℚ) } : QuadNegTwo) =
    (pi : QuadNegTwo) * (y : QuadNegTwo)
  ext <;> simp [coe_pi, y, hre] <;> ring

lemma piBar_dvd_of_chiBarMod17_eq_zero {x : intSubring} (hx : chiBarMod17 x = 0) :
    ∃ y : intSubring, x = piBar * y := by
  have hx' : ((intRe x - 7 * intIm x : ℤ) : ZMod 17) = 0 := by
    simpa [chiBarMod17] using hx
  have hdvd : ((17 : ℕ) : ℤ) ∣ intRe x - 7 * intIm x :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (intRe x - 7 * intIm x) 17).mp hx'
  rcases hdvd with ⟨m, hm⟩
  let y : intSubring := ⟨⟨((intIm x + 3 * m : ℤ) : ℚ), ((intIm x + 2 * m : ℤ) : ℚ)⟩,
    ⟨intIm x + 3 * m, intIm x + 2 * m, rfl⟩⟩
  refine ⟨y, Subtype.ext ?_⟩
  rw [coe_intRe_intIm x]
  have hre : (intRe x : ℚ) = 7 * (intIm x : ℚ) + 17 * (m : ℚ) := by
    norm_num at hm
    have hm' : intRe x = 7 * intIm x + 17 * m := by linarith
    exact_mod_cast hm'
  change ({ re := (intRe x : ℚ), im := (intIm x : ℚ) } : QuadNegTwo) =
    (piBar : QuadNegTwo) * (y : QuadNegTwo)
  ext <;> simp [coe_piBar, y, hre] <;> ring

lemma chiMod17_mul_chiBarMod17 (x : intSubring) :
    chiMod17 x * chiBarMod17 x = (intNorm x : ZMod 17) := by
  have hnn : 0 ≤ intRe x ^ 2 + 2 * intIm x ^ 2 := by positivity
  have hnorm : (intNorm x : ℤ) = intRe x ^ 2 + 2 * intIm x ^ 2 := Int.natAbs_of_nonneg hnn
  have h49 : ((49 : ℤ) : ZMod 17) = (-2 : ℤ) := by decide
  change (intRe x + 7 * intIm x : ZMod 17) * (intRe x - 7 * intIm x : ZMod 17) =
    ((intNorm x : ℤ) : ZMod 17)
  rw [hnorm]
  push_cast
  calc ((intRe x : ZMod 17) + 7 * intIm x) * (intRe x - 7 * intIm x)
      = intRe x ^ 2 - (49 : ℤ) * intIm x ^ 2 := by push_cast; ring
    _ = intRe x ^ 2 - (-2 : ℤ) * intIm x ^ 2 := by rw [h49]
    _ = intRe x ^ 2 + 2 * intIm x ^ 2 := by push_cast; ring

lemma exists_piBar_pow_mul_chiBar_ne_zero {x : intSubring} (hx : x ≠ 0) :
    ∃ (t : ℕ) (w : intSubring), x = piBar ^ t * w ∧ chiBarMod17 w ≠ 0 := by
  have hind : ∀ (n : ℕ) (z : intSubring), z ≠ 0 → intNorm z ≤ n →
      ∃ (t : ℕ) (w : intSubring), z = piBar ^ t * w ∧ chiBarMod17 w ≠ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro z hz0 hzn
      by_cases hcb : chiBarMod17 z = 0
      · rcases piBar_dvd_of_chiBarMod17_eq_zero hcb with ⟨y, rfl⟩
        have hy0 : y ≠ 0 := fun h ↦ hz0 (by rw [h, mul_zero])
        have hny_pos : 0 < intNorm y :=
          Nat.pos_of_ne_zero fun h ↦ hy0 ((intNorm_eq_zero_iff y).mp h)
        have hnorm_eq : intNorm (piBar * y) = 17 * intNorm y := by
          rw [intNorm_mul, intNorm_piBar]
        have hlt : intNorm y < n := by omega
        obtain ⟨t, w, hyw, hwcb⟩ := ih (intNorm y) hlt y hy0 le_rfl
        refine ⟨t + 1, w, ?_, hwcb⟩
        rw [pow_succ', mul_assoc, ← hyw]
      · exact ⟨0, z, by simp, hcb⟩
  exact hind (intNorm x) x hx le_rfl

private lemma zmod17_six_ne_zero : (6 : ZMod 17) ≠ 0 := by decide

lemma exists_pi_pow_of_dvd_pi_pow {x y : intSubring} {m : ℕ}
    (hxy : x * y = pi ^ m) :
    ∃ r : ℕ, x = pi ^ r ∨ x = -(pi ^ r) := by
  have hind : ∀ (r : ℕ) (z : intSubring), intNorm z = 17 ^ r →
      chiBarMod17 z ≠ 0 → ∃ s : ℕ, z = pi ^ s ∨ z = -(pi ^ s) := by
    intro r
    induction r with
    | zero =>
      intro z hz _
      rw [pow_zero] at hz
      have h1 : intRe z ^ 2 + 2 * intIm z ^ 2 = 1 := by
        have hnn : 0 ≤ intRe z ^ 2 + 2 * intIm z ^ 2 := by positivity
        have hcast : (intNorm z : ℤ) = intRe z ^ 2 + 2 * intIm z ^ 2 :=
          Int.natAbs_of_nonneg hnn
        omega
      have him0 : intIm z = 0 := by nlinarith
      have hre1 : intRe z = 1 ∨ intRe z = -1 := by
        rw [him0] at h1
        have hsq : intRe z ^ 2 = 1 := by linarith
        exact sq_eq_one_iff.mp hsq
      refine ⟨0, ?_⟩
      rw [pow_zero]
      rcases hre1 with hr | hr
      · left; apply Subtype.ext; rw [coe_intRe_intIm z, hr, him0]; rfl
      · right; apply Subtype.ext; rw [coe_intRe_intIm z, hr, him0]; ext <;> simp
    | succ r ih =>
      intro z hz hcb
      have hdiv17 : (intNorm z : ZMod 17) = 0 := by
        rw [hz, pow_succ', Nat.cast_mul]
        have h17 : ((17 : ℕ) : ZMod 17) = 0 := by decide
        rw [h17, zero_mul]
      have hprod0 : chiMod17 z * chiBarMod17 z = 0 :=
        (chiMod17_mul_chiBarMod17 z).trans hdiv17
      have : Fact (Nat.Prime 17) := ⟨by decide⟩
      have hchi0 : chiMod17 z = 0 := (mul_eq_zero.mp hprod0).resolve_right hcb
      rcases pi_dvd_of_chiMod17_eq_zero hchi0 with ⟨w, hw⟩
      rw [hw] at hz hcb
      have hnw : intNorm w = 17 ^ r := by
        rw [intNorm_mul, intNorm_pi, pow_succ'] at hz
        omega
      have hwcb : chiBarMod17 w ≠ 0 := by
        intro h0
        apply hcb
        rw [map_mul, h0, mul_zero]
      obtain ⟨s, hs | hs⟩ := ih w hnw hwcb
      · exact ⟨s + 1, Or.inl (by rw [hw, hs, pow_succ'])⟩
      · exact ⟨s + 1, Or.inr (by rw [hw, hs, mul_neg, pow_succ'])⟩
  have hnorm_prod : intNorm x * intNorm y = 17 ^ m := by
    calc intNorm x * intNorm y = intNorm (x * y) := (intNorm_mul x y).symm
      _ = intNorm (pi ^ m) := congrArg intNorm hxy
      _ = 17 ^ m := intNorm_pi_pow m
  have hdvd : intNorm x ∣ 17 ^ m := ⟨intNorm y, hnorm_prod.symm⟩
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 17)).mp hdvd
  have hcb : chiBarMod17 x ≠ 0 := by
    intro h0
    have hprod := congrArg chiBarMod17 hxy
    rw [map_mul, h0, zero_mul, map_pow, chiBarMod17_pi] at hprod
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    exact pow_ne_zero m zmod17_six_ne_zero hprod.symm
  exact hind r x hr hcb

end QuadNegTwo

end QuadNegTwoAlgebra

section LocalizedRingAndCharacteristicSubgroup

open QuadNegTwo

/-- The localized ring $G = \mathbb{Z}[\sqrt{-2}][\pi^{-1}] \le \mathbb{Q}(\sqrt{-2})$ where
$\pi = 3 + 2\sqrt{-2}$. -/
def quadNegTwoSubring : Subring QuadNegTwo where
  carrier := {x : QuadNegTwo | ∃ k : ℕ, (pi : QuadNegTwo) ^ k * x ∈ intSubring}
  mul_mem' := by
    rintro x y ⟨k₁, hx⟩ ⟨k₂, hy⟩
    refine ⟨k₁ + k₂, ?_⟩
    have heq : (pi : QuadNegTwo) ^ (k₁ + k₂) * (x * y) =
        ((pi : QuadNegTwo) ^ k₁ * x) * ((pi : QuadNegTwo) ^ k₂ * y) := by
      rw [pow_add]
      ring
    rw [heq]
    exact intSubring.mul_mem hx hy
  one_mem' := ⟨0, by simp [intSubring.one_mem]⟩
  add_mem' := by
    rintro x y ⟨k₁, hx⟩ ⟨k₂, hy⟩
    refine ⟨k₁ + k₂, ?_⟩
    have hpi_pow : ∀ m : ℕ, (pi : QuadNegTwo) ^ m ∈ intSubring :=
      fun m ↦ intSubring.pow_mem pi.2 m
    have heq : (pi : QuadNegTwo) ^ (k₁ + k₂) * (x + y) =
        (pi : QuadNegTwo) ^ k₂ * ((pi : QuadNegTwo) ^ k₁ * x) +
        (pi : QuadNegTwo) ^ k₁ * ((pi : QuadNegTwo) ^ k₂ * y) := by
      rw [pow_add]
      ring
    rw [heq]
    exact intSubring.add_mem (intSubring.mul_mem (hpi_pow k₂) hx)
      (intSubring.mul_mem (hpi_pow k₁) hy)
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨k, hx⟩
    exact ⟨k, by rw [mul_neg]; exact intSubring.neg_mem hx⟩

lemma intSubring_le_quadNegTwoSubring : intSubring ≤ quadNegTwoSubring :=
  fun x hx ↦ ⟨0, by simpa using hx⟩

lemma piInv_mem_quadNegTwoSubring : piInv ∈ quadNegTwoSubring :=
  ⟨1, by rw [pow_one, pi_mul_piInv]; exact intSubring.one_mem⟩

lemma twoSqrt_mem_quadNegTwoSubring : (⟨0, 2⟩ : QuadNegTwo) ∈ quadNegTwoSubring :=
  intSubring_le_quadNegTwoSubring ⟨0, 2, rfl⟩

/-- The subring $R_2 = \mathbb{Z} + 2\mathbb{Z}[\sqrt{-2}] \le \mathbb{Z}[\sqrt{-2}]$. -/
def evenImIntSubring : Subring QuadNegTwo where
  carrier := {x : QuadNegTwo | ∃ a c : ℤ, x = ⟨a, 2 * c⟩}
  mul_mem' := by
    rintro x y ⟨a₁, c₁, rfl⟩ ⟨a₂, c₂, rfl⟩
    refine ⟨a₁ * a₂ - 8 * c₁ * c₂, a₁ * c₂ + c₁ * a₂, ?_⟩
    ext <;> simp <;> ring
  one_mem' := ⟨1, 0, by ext <;> simp⟩
  add_mem' := by
    rintro x y ⟨a₁, c₁, rfl⟩ ⟨a₂, c₂, rfl⟩
    refine ⟨a₁ + a₂, c₁ + c₂, ?_⟩
    ext
    · simp only [add_re]; push_cast; rfl
    · simp only [add_im]; push_cast; ring
  zero_mem' := ⟨0, 0, by ext <;> simp⟩
  neg_mem' := by
    rintro x ⟨a, c, rfl⟩
    exact ⟨-a, -c, by ext <;> simp⟩

/-- The characteristic subring $C = (\mathbb{Z} + 2\mathbb{Z}[\sqrt{-2}])[\pi^{-1}] \le G$. -/
def charEvenSubring : Subring QuadNegTwo where
  carrier := {x : QuadNegTwo | ∃ k : ℕ, (pi : QuadNegTwo) ^ k * x ∈ evenImIntSubring}
  mul_mem' := by
    rintro x y ⟨k₁, hx⟩ ⟨k₂, hy⟩
    refine ⟨k₁ + k₂, ?_⟩
    have heq : (pi : QuadNegTwo) ^ (k₁ + k₂) * (x * y) =
        ((pi : QuadNegTwo) ^ k₁ * x) * ((pi : QuadNegTwo) ^ k₂ * y) := by
      rw [pow_add]
      ring
    rw [heq]
    exact evenImIntSubring.mul_mem hx hy
  one_mem' := ⟨0, by simp [evenImIntSubring.one_mem]⟩
  add_mem' := by
    rintro x y ⟨k₁, hx⟩ ⟨k₂, hy⟩
    refine ⟨k₁ + k₂, ?_⟩
    have hpi_even : (pi : QuadNegTwo) ∈ evenImIntSubring :=
      ⟨3, 1, by ext <;> simp [coe_pi]⟩
    have heq : (pi : QuadNegTwo) ^ (k₁ + k₂) * (x + y) =
        (pi : QuadNegTwo) ^ k₂ * ((pi : QuadNegTwo) ^ k₁ * x) +
        (pi : QuadNegTwo) ^ k₁ * ((pi : QuadNegTwo) ^ k₂ * y) := by
      rw [pow_add]
      ring
    rw [heq]
    exact evenImIntSubring.add_mem
      (evenImIntSubring.mul_mem (evenImIntSubring.pow_mem hpi_even k₂) hx)
      (evenImIntSubring.mul_mem (evenImIntSubring.pow_mem hpi_even k₁) hy)
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨k, hx⟩
    exact ⟨k, by rw [mul_neg]; exact evenImIntSubring.neg_mem hx⟩

lemma charEvenSubring_le_quadNegTwoSubring : charEvenSubring ≤ quadNegTwoSubring := by
  rintro x ⟨k, a, c, hx⟩
  refine ⟨k, a, 2 * c, ?_⟩
  rw [hx]
  push_cast
  rfl

lemma piInv_mem_charEvenSubring : piInv ∈ charEvenSubring :=
  ⟨1, by rw [pow_one, pi_mul_piInv]; exact evenImIntSubring.one_mem⟩

lemma twoSqrt_mem_charEvenSubring : (⟨0, 2⟩ : QuadNegTwo) ∈ charEvenSubring :=
  ⟨0, 0, 1, by ext <;> simp⟩

private lemma pi_mod2 (n : ℕ) :
    ∃ p q : ℤ, (pi : QuadNegTwo) ^ n = ⟨2 * p + 1, 2 * q⟩ := by
  induction n with
  | zero => exact ⟨0, 0, by ext <;> simp⟩
  | succ n ih =>
    rcases ih with ⟨p, q, hq⟩
    refine ⟨3 * p - 4 * q + 1, 3 * q + 2 * p + 1, ?_⟩
    rw [pow_succ, hq]
    ext <;> simp [coe_pi] <;> ring

private lemma coe_rat_mul (q : ℚ) (x : QuadNegTwo) :
    (⟨q, 0⟩ : QuadNegTwo) * x = ⟨q * x.re, q * x.im⟩ := by
  ext <;> simp

private lemma mk_zero_pow (q : ℚ) (k : ℕ) :
    (⟨q, 0⟩ : QuadNegTwo) ^ k = ⟨q ^ k, 0⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext
    · simp; ring
    · simp

private lemma zmod17_six_ne_zero : (6 : ZMod 17) ≠ 0 := by decide

private lemma endomorphism_eq_mul_of_subring (S : Subring QuadNegTwo)
    (hS_le : S ≤ quadNegTwoSubring) (hS_piInv : piInv ∈ S)
    (hS_twoSqrt : (⟨0, 2⟩ : QuadNegTwo) ∈ S)
    (φ : S →+ S) :
    ∃ α : S, ∀ x : S, φ x = α * x := by
  let u : QuadNegTwo := (φ 1 : QuadNegTwo)
  let v : QuadNegTwo := (φ ⟨⟨0, 2⟩, hS_twoSqrt⟩ : QuadNegTwo)
  let α : QuadNegTwo := ⟨1 / 2, 0⟩ * (u + ⟨0, -1 / 4⟩ * v)
  let β : QuadNegTwo := ⟨1 / 2, 0⟩ * (u - ⟨0, -1 / 4⟩ * v)
  have hformula : ∀ x : QuadNegTwo,
      ⟨x.re, 0⟩ * u + ⟨x.im / 2, 0⟩ * v = α * x + β * x.conj := by
    intro x
    ext <;> simp [α, β] <;> ring
  have hφ_eval : ∀ x : S,
      (φ x : QuadNegTwo) = α * (x : QuadNegTwo) + β * (x : QuadNegTwo).conj := by
    intro x
    rcases hS_le x.2 with ⟨k, hx_int⟩
    have hx_R : (17 : QuadNegTwo) ^ k * (x : QuadNegTwo) ∈ intSubring := by
      have heq : (17 : QuadNegTwo) ^ k * (x : QuadNegTwo) =
          (piBar : QuadNegTwo) ^ k * ((pi : QuadNegTwo) ^ k * (x : QuadNegTwo)) := by
        rw [← mul_assoc, ← mul_pow, mul_comm (piBar : QuadNegTwo) (pi : QuadNegTwo), pi_mul_piBar]
      rw [heq]
      exact intSubring.mul_mem (intSubring.pow_mem piBar.2 k) hx_int
    rcases hx_R with ⟨m₁, m₂, hm⟩
    have hpow17 : (17 : QuadNegTwo) ^ k = ⟨(17 : ℚ) ^ k, 0⟩ := by
      rw [show (17 : QuadNegTwo) = ⟨17, 0⟩ from rfl, mk_zero_pow]
    have hsmul_eq : ((2 * 17 ^ k : ℕ) • x : S) =
        (2 * m₁ : ℤ) • (1 : S) + m₂ • ⟨⟨0, 2⟩, hS_twoSqrt⟩ := by
      apply Subtype.ext
      have hlhs : (((2 * 17 ^ k : ℕ) • x : S) : QuadNegTwo) =
          ⟨((2 * 17 ^ k : ℕ) : ℚ) * (x : QuadNegTwo).re,
           ((2 * 17 ^ k : ℕ) : ℚ) * (x : QuadNegTwo).im⟩ := by
        change (2 * 17 ^ k : ℕ) • (x : QuadNegTwo) = _
        ext <;> simp only [nsmul_re, nsmul_im]
      have hmul17 : (2 : QuadNegTwo) * ((17 : QuadNegTwo) ^ k * (x : QuadNegTwo)) =
          ⟨((2 * 17 ^ k : ℕ) : ℚ) * (x : QuadNegTwo).re,
           ((2 * 17 ^ k : ℕ) : ℚ) * (x : QuadNegTwo).im⟩ := by
        rw [show (2 : QuadNegTwo) = ⟨2, 0⟩ from rfl, hpow17, coe_rat_mul, coe_rat_mul]
        ext <;> dsimp <;> push_cast <;> ring
      have hrhs :
          (((2 * m₁ : ℤ) • (1 : S) + m₂ • ⟨⟨0, 2⟩, hS_twoSqrt⟩ : S) : QuadNegTwo) =
          ⟨2 * m₁, 2 * m₂⟩ := by
        change (2 * m₁ : ℤ) • (1 : QuadNegTwo) + m₂ • (⟨0, 2⟩ : QuadNegTwo) = _
        ext <;> simp only [add_re, add_im, zsmul_re, zsmul_im, one_re, one_im] <;>
          push_cast <;> ring
      rw [hlhs, ← hmul17, hm, hrhs, show (2 : QuadNegTwo) = ⟨2, 0⟩ from rfl, coe_rat_mul]
    have hφ_smul := congrArg (fun z : S ↦ (φ z : QuadNegTwo)) hsmul_eq
    have hL : (φ ((2 * 17 ^ k : ℕ) • x) : QuadNegTwo) =
        (2 * 17 ^ k : ℕ) • (φ x : QuadNegTwo) := by
      rw [map_nsmul]
      rfl
    have hR : (φ ((2 * m₁ : ℤ) • (1 : S) + m₂ • ⟨⟨0, 2⟩, hS_twoSqrt⟩) : QuadNegTwo) =
        (2 * m₁ : ℤ) • u + m₂ • v := by
      rw [map_add, map_zsmul, map_zsmul]
      rfl
    rw [hL, hR] at hφ_smul
    have h2_17 : (2 : QuadNegTwo) * ((17 : QuadNegTwo) ^ k * (x : QuadNegTwo)) =
        ⟨2 * m₁, 2 * m₂⟩ := by
      rw [hm, show (2 : QuadNegTwo) = ⟨2, 0⟩ from rfl, coe_rat_mul]
    have h2_17_lhs : (2 : QuadNegTwo) * ((17 : QuadNegTwo) ^ k * (x : QuadNegTwo)) =
        ⟨((2 * 17 ^ k : ℕ) : ℚ) * (x : QuadNegTwo).re,
         ((2 * 17 ^ k : ℕ) : ℚ) * (x : QuadNegTwo).im⟩ := by
      rw [show (2 : QuadNegTwo) = ⟨2, 0⟩ from rfl, hpow17, coe_rat_mul, coe_rat_mul]
      ext <;> dsimp <;> push_cast <;> ring
    rw [h2_17_lhs] at h2_17
    have hre_val : ((2 * 17 ^ k : ℕ) : ℚ) * (x : QuadNegTwo).re = 2 * m₁ :=
      congrArg re h2_17
    have him_val : ((2 * 17 ^ k : ℕ) : ℚ) * (x : QuadNegTwo).im = 2 * m₂ :=
      congrArg im h2_17
    have hscaled : (2 * 17 ^ k : ℕ) • (φ x : QuadNegTwo) =
        (2 * 17 ^ k : ℕ) • (α * (x : QuadNegTwo) + β * (x : QuadNegTwo).conj) := by
      rw [hφ_smul, ← hformula x]
      ext
      · simp only [nsmul_re, add_re, zsmul_re, mul_re, mul_zero, zero_mul, sub_zero]
        rw [show ((2 * 17 ^ k : ℕ) : ℚ) * ((x : QuadNegTwo).re * u.re +
            (x : QuadNegTwo).im / 2 * v.re) =
            (((2 * 17 ^ k : ℕ) : ℚ) * (x : QuadNegTwo).re) * u.re +
            (((2 * 17 ^ k : ℕ) : ℚ) * (x : QuadNegTwo).im) / 2 * v.re by ring,
          hre_val, him_val]
        push_cast
        ring
      · simp only [nsmul_im, add_im, zsmul_im, mul_im, zero_mul, add_zero]
        rw [show ((2 * 17 ^ k : ℕ) : ℚ) * ((x : QuadNegTwo).re * u.im +
            (x : QuadNegTwo).im / 2 * v.im) =
            (((2 * 17 ^ k : ℕ) : ℚ) * (x : QuadNegTwo).re) * u.im +
            (((2 * 17 ^ k : ℕ) : ℚ) * (x : QuadNegTwo).im) / 2 * v.im by ring,
          hre_val, him_val]
        push_cast
        ring
    exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute
      (Nat.mul_ne_zero (by decide) (pow_ne_zero k (by decide))) (AddCommute.all _ _) hscaled
  have hβ : β = 0 := by
    let D : ℕ := 4 * α.re.den * α.im.den * β.re.den * β.im.den
    have hD_pos : 0 < D := by
      have h1 := α.re.den_nz
      have h2 := α.im.den_nz
      have h3 := β.re.den_nz
      have h4 := β.im.den_nz
      positivity
    have hD_rat : ∀ q : ℚ, (q.den : ℕ) ∣ D → ∃ n : ℤ, (D : ℚ) * q = n := by
      intro q hq
      rcases hq with ⟨c, hc⟩
      refine ⟨q.num * c, ?_⟩
      have hqd := q.num_div_den
      have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      calc (D : ℚ) * q = ((q.den * c : ℕ) : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
            rw [hc, hqd]
        _ = (q.num : ℚ) * (c : ℚ) := by push_cast; field_simp
        _ = ((q.num * c : ℤ) : ℚ) := by push_cast; ring
    have hDα : (D : QuadNegTwo) * α ∈ intSubring := by
      obtain ⟨a₁, ha₁⟩ := hD_rat α.re ⟨4 * α.im.den * β.re.den * β.im.den, by dsimp [D]; ring⟩
      obtain ⟨a₂, ha₂⟩ := hD_rat α.im ⟨4 * α.re.den * β.re.den * β.im.den, by dsimp [D]; ring⟩
      exact ⟨a₁, a₂, by ext <;> simp [ha₁, ha₂]⟩
    have hDβ : (D : QuadNegTwo) * β ∈ intSubring := by
      obtain ⟨b₁, hb₁⟩ := hD_rat β.re ⟨4 * α.re.den * α.im.den * β.im.den, by dsimp [D]; ring⟩
      obtain ⟨b₂, hb₂⟩ := hD_rat β.im ⟨4 * α.re.den * α.im.den * β.re.den, by dsimp [D]; ring⟩
      exact ⟨b₁, b₂, by ext <;> simp [hb₁, hb₂]⟩
    by_contra hβ0
    have hDβ0 : (⟨(D : QuadNegTwo) * β, hDβ⟩ : intSubring) ≠ 0 := by
      intro h0
      have hval : (D : QuadNegTwo) * β = 0 := congrArg Subtype.val h0
      have hre : (D : ℚ) * β.re = 0 := by
        simpa only [mul_re, natCast_re, natCast_im, zero_mul, mul_zero, sub_zero, zero_re] using
          congrArg re hval
      have him : (D : ℚ) * β.im = 0 := by
        simpa only [mul_im, natCast_re, natCast_im, zero_mul, mul_zero, add_zero, zero_im] using
          congrArg im hval
      have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      exact hβ0 (by ext <;> simp [(mul_eq_zero.mp hre).resolve_left hD0,
        (mul_eq_zero.mp him).resolve_left hD0])
    obtain ⟨t, w, hw_eq, hw_cb⟩ := exists_piBar_pow_mul_chiBar_ne_zero hDβ0
    let k : ℕ := t + 1
    let xk : S := ⟨piInv ^ k, S.pow_mem hS_piInv k⟩
    have hφxk_G : (φ xk : QuadNegTwo) ∈ quadNegTwoSubring := hS_le (φ xk).2
    rcases hφxk_G with ⟨r, hr_int⟩
    have hpi_pow_piInv : (pi : QuadNegTwo) ^ k * piInv ^ k = 1 := by
      rw [← mul_pow, pi_mul_piInv, one_pow]
    have hpiBar_pow_conj : (piBar : QuadNegTwo) ^ k * (piInv.conj) ^ k = 1 := by
      rw [← mul_pow, piBar_mul_conj_piInv, one_pow]
    have hmain : (pi : QuadNegTwo) ^ r * (pi : QuadNegTwo) ^ k *
        ((D : QuadNegTwo) * (piBar : QuadNegTwo) ^ k * (φ xk : QuadNegTwo)) =
        (piBar : QuadNegTwo) ^ k * ((D : QuadNegTwo) * ((pi : QuadNegTwo) ^ k *
          ((pi : QuadNegTwo) ^ r * (φ xk : QuadNegTwo)))) := by
      ring
    have hrhs_int : (D : QuadNegTwo) * ((pi : QuadNegTwo) ^ k *
        ((pi : QuadNegTwo) ^ r * (φ xk : QuadNegTwo))) ∈ intSubring :=
      intSubring.mul_mem ⟨D, 0, by ext <;> simp⟩
        (intSubring.mul_mem (intSubring.pow_mem pi.2 k) hr_int)
    have hconj_pow : (piInv ^ k).conj = (piInv.conj) ^ k := by
      clear hr_int hmain hrhs_int
      induction k with
      | zero => ext <;> simp
      | succ m ih => rw [pow_succ, QuadNegTwo.conj_mul, ih, pow_succ]
    have hlhs_eq : (pi : QuadNegTwo) ^ r * (pi : QuadNegTwo) ^ k *
        ((D : QuadNegTwo) * (piBar : QuadNegTwo) ^ k * (φ xk : QuadNegTwo)) =
        (piBar : QuadNegTwo) ^ k * ((pi : QuadNegTwo) ^ r * ((D : QuadNegTwo) * α)) +
        ((D : QuadNegTwo) * β) * (pi : QuadNegTwo) ^ (r + k) := by
      have hxk_val : (xk : QuadNegTwo) = piInv ^ k := rfl
      rw [hφ_eval xk, hxk_val, hconj_pow]
      calc (pi : QuadNegTwo) ^ r * (pi : QuadNegTwo) ^ k *
            ((D : QuadNegTwo) * (piBar : QuadNegTwo) ^ k *
              (α * piInv ^ k + β * piInv.conj ^ k))
          = (piBar : QuadNegTwo) ^ k * ((pi : QuadNegTwo) ^ r * ((D : QuadNegTwo) * α)) *
              ((pi : QuadNegTwo) ^ k * piInv ^ k) +
            ((D : QuadNegTwo) * β) * ((pi : QuadNegTwo) ^ r * (pi : QuadNegTwo) ^ k) *
              ((piBar : QuadNegTwo) ^ k * piInv.conj ^ k) := by ring
        _ = (piBar : QuadNegTwo) ^ k * ((pi : QuadNegTwo) ^ r * ((D : QuadNegTwo) * α)) * 1 +
            ((D : QuadNegTwo) * β) * (pi : QuadNegTwo) ^ (r + k) * 1 := by
            rw [hpi_pow_piInv, hpiBar_pow_conj, ← pow_add (pi : QuadNegTwo) r k]
        _ = (piBar : QuadNegTwo) ^ k * ((pi : QuadNegTwo) ^ r * ((D : QuadNegTwo) * α)) +
            ((D : QuadNegTwo) * β) * (pi : QuadNegTwo) ^ (r + k) := by ring
    let A0 : intSubring := ⟨_, intSubring.mul_mem (intSubring.pow_mem pi.2 r) hDα⟩
    let Z0 : intSubring := ⟨_, hrhs_int⟩
    have hw_int : (w : QuadNegTwo) * (pi : QuadNegTwo) ^ (r + k) =
        (piBar : QuadNegTwo) * ((Z0 : QuadNegTwo) - (A0 : QuadNegTwo)) := by
      have hdiff : (piBar : QuadNegTwo) ^ t *
          ((w : QuadNegTwo) * (pi : QuadNegTwo) ^ (r + k)) =
          (piBar : QuadNegTwo) ^ t *
            ((piBar : QuadNegTwo) * ((Z0 : QuadNegTwo) - (A0 : QuadNegTwo))) := by
        have hDB : ((D : QuadNegTwo) * β) = (piBar : QuadNegTwo) ^ t * (w : QuadNegTwo) :=
          congrArg Subtype.val hw_eq
        have hpowk : (piBar : QuadNegTwo) ^ k = (piBar : QuadNegTwo) ^ t * (piBar : QuadNegTwo) :=
          pow_succ (piBar : QuadNegTwo) t
        have hcomb := hlhs_eq.symm.trans hmain
        rw [hDB, hpowk] at hcomb
        calc (piBar : QuadNegTwo) ^ t * ((w : QuadNegTwo) * (pi : QuadNegTwo) ^ (r + k))
            = (piBar : QuadNegTwo) ^ t * (w : QuadNegTwo) * (pi : QuadNegTwo) ^ (r + k) := by ring
          _ = ((piBar : QuadNegTwo) ^ t * (piBar : QuadNegTwo)) * (Z0 : QuadNegTwo) -
              ((piBar : QuadNegTwo) ^ t * (piBar : QuadNegTwo)) * (A0 : QuadNegTwo) :=
              eq_sub_of_add_eq' hcomb
          _ = (piBar : QuadNegTwo) ^ t *
              ((piBar : QuadNegTwo) * ((Z0 : QuadNegTwo) - (A0 : QuadNegTwo))) := by ring
      exact mul_left_cancel₀ (pow_ne_zero t piBar_ne_zero) hdiff
    have hw_sub : w * pi ^ (r + k) = piBar * (Z0 - A0) := Subtype.ext hw_int
    have hchi_eq := congrArg chiBarMod17 hw_sub
    rw [map_mul, map_pow, map_mul, chiBarMod17_piBar, zero_mul, chiBarMod17_pi] at hchi_eq
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    have h6 : (6 : ZMod 17) ^ (r + k) ≠ 0 := pow_ne_zero _ zmod17_six_ne_zero
    exact hw_cb ((mul_eq_zero.mp hchi_eq).resolve_right h6)
  have hα_mul : ∀ x : S, (φ x : QuadNegTwo) = α * (x : QuadNegTwo) := by
    intro x
    rw [hφ_eval x, hβ, zero_mul, add_zero]
  have hαS : α ∈ S := by
    have h1 := hα_mul 1
    rw [Subring.coe_one, mul_one] at h1
    exact h1 ▸ (φ 1).2
  refine ⟨⟨α, hαS⟩, fun x ↦ Subtype.ext (hα_mul x)⟩

end LocalizedRingAndCharacteristicSubgroup

section MainTheoremExample

open QuadNegTwo

private lemma div_floor_half_bound (q : ℚ) :
    ∃ m : ℤ, |q - m| ≤ (1 / 2 : ℚ) := by
  refine ⟨round q, ?_⟩
  simpa using abs_sub_round q

/-- Norm-Euclidean division in `QuadNegTwo.intSubring`: for any `x, y ∈ intSubring` with
`y ≠ 0`, there exist `q, r ∈ intSubring` with `x = q * y + r` and `intNorm r < intNorm y`. -/
private lemma euclidean_intSubring (x y : intSubring) (hy : y ≠ 0) :
    ∃ q r : intSubring, x = q * y + r ∧ intNorm r < intNorm y := by
  have hy0 : (y : QuadNegTwo) ≠ 0 := fun h ↦ hy (Subtype.ext h)
  have hny : (y : QuadNegTwo).norm ≠ 0 := fun h ↦ hy0 ((norm_eq_zero_iff _).mp h)
  let z : QuadNegTwo := (x : QuadNegTwo) * (y : QuadNegTwo).ratInv
  obtain ⟨m, hm⟩ := div_floor_half_bound z.re
  obtain ⟨n, hn⟩ := div_floor_half_bound z.im
  let q : intSubring := ⟨⟨m, n⟩, ⟨m, n, rfl⟩⟩
  let r : intSubring := x - q * y
  refine ⟨q, r, (add_sub_cancel _ _).symm, ?_⟩
  have hnorm_lt : ((r : QuadNegTwo)).norm < ((y : QuadNegTwo)).norm := by
    have hz_diff : (z - (q : QuadNegTwo)).norm ≤ 3 / 4 := by
      have hm2 : (z.re - m) ^ 2 ≤ (1 / 2 : ℚ) ^ 2 := sq_le_sq' (by linarith [abs_le.mp hm])
        (by linarith [abs_le.mp hm])
      have hn2 : (z.im - n) ^ 2 ≤ (1 / 2 : ℚ) ^ 2 := sq_le_sq' (by linarith [abs_le.mp hn])
        (by linarith [abs_le.mp hn])
      change (z.re - (m : ℚ)) ^ 2 + 2 * (z.im - (n : ℚ)) ^ 2 ≤ 3 / 4
      linarith
    have hr_eq : (r : QuadNegTwo) = (z - (q : QuadNegTwo)) * (y : QuadNegTwo) := by
      change (x : QuadNegTwo) - (q : QuadNegTwo) * (y : QuadNegTwo) =
        ((x : QuadNegTwo) * (y : QuadNegTwo).ratInv - (q : QuadNegTwo)) * (y : QuadNegTwo)
      rw [sub_mul, mul_assoc, mul_comm (y : QuadNegTwo).ratInv (y : QuadNegTwo), mul_ratInv hy0,
        mul_one]
    rw [hr_eq, QuadNegTwo.norm_mul]
    have hny_pos : 0 < (y : QuadNegTwo).norm :=
      lt_of_le_of_ne (norm_nonneg _) hny.symm
    nlinarith
  rw [← @Nat.cast_lt ℚ, intNorm_cast, intNorm_cast]
  exact hnorm_lt

/-- The localized group `quadNegTwoSubring` is a strongly IFI-group (and hence an IFI-group). -/
theorem isStronglyIFI_quadNegTwoSubring : IsStronglyIFI quadNegTwoSubring := by
  classical
  refine ⟨⟨0, 1, zero_ne_one⟩, fun F₁ F₂ hF₁ h1b hF₂ h2b ↦ ?_⟩
  have hprincipal : ∀ (F : AddSubgroup quadNegTwoSubring), IsFullyInvariant F → F ≠ ⊥ →
      ∃ γ : quadNegTwoSubring, γ ≠ 0 ∧ Nonempty (quadNegTwoSubring ≃+ F) := by
    intro F hF hFb
    have hF_mul : ∀ (α : quadNegTwoSubring) {x : quadNegTwoSubring}, x ∈ F → α * x ∈ F := by
      intro α x hx
      let φ : quadNegTwoSubring →+ quadNegTwoSubring :=
        { toFun := fun z ↦ α * z
          map_zero' := mul_zero α
          map_add' := mul_add α }
      exact (isFullyInvariant_iff F).mp hF φ hx
    let S : Set ℕ := {n : ℕ | 0 < n ∧ ∃ γ : intSubring, γ ≠ 0 ∧
      (⟨(γ : QuadNegTwo), intSubring_le_quadNegTwoSubring γ.2⟩ : quadNegTwoSubring) ∈ F ∧
      intNorm γ = n}
    have hS_ne : S.Nonempty := by
      obtain ⟨x, hxF, hx0⟩ : ∃ x ∈ F, x ≠ 0 := by
        by_contra hno
        push Not at hno
        exact hFb (eq_bot_iff.mpr fun z hz ↦ hno z hz)
      rcases x.2 with ⟨k, hk⟩
      let γ : intSubring := ⟨(pi : QuadNegTwo) ^ k * (x : QuadNegTwo), hk⟩
      have hpi_k_mem : (pi : QuadNegTwo) ^ k ∈ quadNegTwoSubring :=
        intSubring_le_quadNegTwoSubring (intSubring.pow_mem pi.2 k)
      have hγ_F : (⟨(γ : QuadNegTwo), intSubring_le_quadNegTwoSubring γ.2⟩ :
          quadNegTwoSubring) ∈ F := by
        have hmul_eq : (⟨(γ : QuadNegTwo), intSubring_le_quadNegTwoSubring γ.2⟩ :
            quadNegTwoSubring) =
            ⟨(pi : QuadNegTwo) ^ k, hpi_k_mem⟩ * x := Subtype.ext rfl
        rw [hmul_eq]
        exact hF_mul _ hxF
      have hγ0 : γ ≠ 0 := by
        intro h0
        have hval : (pi : QuadNegTwo) ^ k * (x : QuadNegTwo) = 0 := congrArg Subtype.val h0
        have hx0' := (mul_eq_zero.mp hval).resolve_left (pow_ne_zero k pi_ne_zero)
        exact hx0 (Subtype.ext hx0')
      have hn_pos : 0 < intNorm γ :=
        Nat.pos_of_ne_zero fun h ↦ hγ0 ((intNorm_eq_zero_iff γ).mp h)
      exact ⟨intNorm γ, hn_pos, γ, hγ0, hγ_F, rfl⟩
    let n₀ := Nat.find hS_ne
    have hn₀ := Nat.find_spec hS_ne
    rcases hn₀ with ⟨_, γ, hγ0, hγF, hγnorm⟩
    let γG : quadNegTwoSubring := ⟨(γ : QuadNegTwo), intSubring_le_quadNegTwoSubring γ.2⟩
    have hγG0 : γG ≠ 0 := fun h ↦ hγ0 (Subtype.ext (congrArg Subtype.val h : (γ : QuadNegTwo) = 0))
    have hF_eq : ∀ z ∈ F, ∃ y : quadNegTwoSubring, γG * y = z := by
      intro z hzF
      rcases z.2 with ⟨k, hk⟩
      let xz : intSubring := ⟨(pi : QuadNegTwo) ^ k * (z : QuadNegTwo), hk⟩
      have hxzF : (⟨(xz : QuadNegTwo), intSubring_le_quadNegTwoSubring xz.2⟩ :
          quadNegTwoSubring) ∈ F := by
        have hpi_k_mem : (pi : QuadNegTwo) ^ k ∈ quadNegTwoSubring :=
          intSubring_le_quadNegTwoSubring (intSubring.pow_mem pi.2 k)
        have hmul_eq : (⟨(xz : QuadNegTwo), intSubring_le_quadNegTwoSubring xz.2⟩ :
            quadNegTwoSubring) =
            ⟨(pi : QuadNegTwo) ^ k, hpi_k_mem⟩ * z := Subtype.ext rfl
        rw [hmul_eq]
        exact hF_mul _ hzF
      obtain ⟨q, r, hqr, hrlt⟩ := euclidean_intSubring xz γ hγ0
      have hr0 : r = 0 := by
        by_contra hrne
        have hr_pos : 0 < intNorm r :=
          Nat.pos_of_ne_zero fun h ↦ hrne ((intNorm_eq_zero_iff r).mp h)
        have hrF : (⟨(r : QuadNegTwo), intSubring_le_quadNegTwoSubring r.2⟩ :
            quadNegTwoSubring) ∈ F := by
          have hr_eq : (⟨(r : QuadNegTwo), intSubring_le_quadNegTwoSubring r.2⟩ :
              quadNegTwoSubring) =
              ⟨(xz : QuadNegTwo), intSubring_le_quadNegTwoSubring xz.2⟩ -
              ⟨(q : QuadNegTwo), intSubring_le_quadNegTwoSubring q.2⟩ * γG := by
            apply Subtype.ext
            have hqr_val : (xz : QuadNegTwo) =
                (q : QuadNegTwo) * (γ : QuadNegTwo) + (r : QuadNegTwo) :=
              congrArg Subtype.val hqr
            change (r : QuadNegTwo) = (xz : QuadNegTwo) - (q : QuadNegTwo) * (γ : QuadNegTwo)
            exact eq_sub_of_add_eq' hqr_val.symm
          rw [hr_eq]
          exact F.sub_mem hxzF (hF_mul _ hγF)
        have hr_in_S : intNorm r ∈ S := ⟨hr_pos, r, hrne, hrF, rfl⟩
        have hle := Nat.find_min' hS_ne hr_in_S
        omega
      rw [hr0, add_zero] at hqr
      let y : quadNegTwoSubring :=
        ⟨(q : QuadNegTwo) * piInv ^ k, quadNegTwoSubring.mul_mem
          (intSubring_le_quadNegTwoSubring q.2)
          (quadNegTwoSubring.pow_mem piInv_mem_quadNegTwoSubring k)⟩
      refine ⟨y, Subtype.ext ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero k pi_ne_zero)
      have hpi_k_inv : (pi : QuadNegTwo) ^ k * piInv ^ k = 1 := by
        rw [← mul_pow, pi_mul_piInv, one_pow]
      change (pi : QuadNegTwo) ^ k * ((γ : QuadNegTwo) * ((q : QuadNegTwo) * piInv ^ k)) =
        (pi : QuadNegTwo) ^ k * (z : QuadNegTwo)
      have hxz_val : (pi : QuadNegTwo) ^ k * (z : QuadNegTwo) = (xz : QuadNegTwo) := rfl
      have hqr_val : (xz : QuadNegTwo) = (q : QuadNegTwo) * (γ : QuadNegTwo) :=
        congrArg Subtype.val hqr
      rw [hxz_val, hqr_val]
      calc (pi : QuadNegTwo) ^ k * ((γ : QuadNegTwo) * ((q : QuadNegTwo) * piInv ^ k))
          = ((q : QuadNegTwo) * (γ : QuadNegTwo)) * ((pi : QuadNegTwo) ^ k * piInv ^ k) := by
            ring
        _ = (q : QuadNegTwo) * (γ : QuadNegTwo) := by rw [hpi_k_inv, mul_one]
    let φ : quadNegTwoSubring →+ F :=
      { toFun := fun y ↦ ⟨γG * y, by have := hF_mul y hγF; rwa [mul_comm] at this⟩
        map_zero' := Subtype.ext (mul_zero γG)
        map_add' := fun a b ↦ Subtype.ext (mul_add γG a b) }
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      have hval : (γG : QuadNegTwo) * (a : QuadNegTwo) = (γG : QuadNegTwo) * (b : QuadNegTwo) :=
        congrArg (fun z : F ↦ (z.1 : QuadNegTwo)) hab
      have hγ_q0 : (γG : QuadNegTwo) ≠ 0 := fun h ↦ hγG0 (Subtype.ext h)
      exact Subtype.ext (mul_left_cancel₀ hγ_q0 hval)
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨z, hz⟩
      obtain ⟨y, hy⟩ := hF_eq z hz
      exact ⟨y, Subtype.ext hy⟩
    exact ⟨γG, hγG0, ⟨AddEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩⟩
  obtain ⟨_, _, ⟨e₁⟩⟩ := hprincipal F₁ hF₁ h1b
  obtain ⟨_, _, ⟨e₂⟩⟩ := hprincipal F₂ hF₂ h2b
  exact ⟨e₁.symm.trans e₂⟩

/-- Every additive automorphism of `quadNegTwoSubring` is multiplication by `± π^k`. -/
private lemma addAut_quadNegTwoSubring (e : quadNegTwoSubring ≃+ quadNegTwoSubring) :
    ∃ (m : ℤ), ∀ x : quadNegTwoSubring,
      (e x : QuadNegTwo) =
        (if 0 ≤ m then (pi : QuadNegTwo) ^ m.toNat else piInv ^ (-m).toNat) *
          (x : QuadNegTwo) ∨
      (e x : QuadNegTwo) =
        -(if 0 ≤ m then (pi : QuadNegTwo) ^ m.toNat else piInv ^ (-m).toNat) *
          (x : QuadNegTwo) := by
  obtain ⟨u, hu⟩ := endomorphism_eq_mul_of_subring quadNegTwoSubring (le_refl _)
    piInv_mem_quadNegTwoSubring twoSqrt_mem_quadNegTwoSubring e.toAddMonoidHom
  obtain ⟨v, hv⟩ := endomorphism_eq_mul_of_subring quadNegTwoSubring (le_refl _)
    piInv_mem_quadNegTwoSubring twoSqrt_mem_quadNegTwoSubring e.symm.toAddMonoidHom
  have huv : u * v = 1 := by
    have h1 : e (e.symm 1) = 1 := e.apply_symm_apply 1
    change e.toAddMonoidHom (e.symm.toAddMonoidHom 1) = 1 at h1
    rw [hu (e.symm.toAddMonoidHom 1), hv 1, mul_one] at h1
    exact h1
  rcases u.2 with ⟨k, hk⟩
  rcases v.2 with ⟨l, hl⟩
  let a : intSubring := ⟨(pi : QuadNegTwo) ^ k * (u : QuadNegTwo), hk⟩
  let b : intSubring := ⟨(pi : QuadNegTwo) ^ l * (v : QuadNegTwo), hl⟩
  have hab : a * b = pi ^ (k + l) := by
    apply Subtype.ext
    have huv_val : (u : QuadNegTwo) * (v : QuadNegTwo) = 1 := congrArg Subtype.val huv
    change ((pi : QuadNegTwo) ^ k * (u : QuadNegTwo)) * ((pi : QuadNegTwo) ^ l * (v : QuadNegTwo)) =
      (pi : QuadNegTwo) ^ (k + l)
    rw [pow_add]
    calc (pi : QuadNegTwo) ^ k * (u : QuadNegTwo) * ((pi : QuadNegTwo) ^ l * (v : QuadNegTwo))
        = (pi : QuadNegTwo) ^ k * (pi : QuadNegTwo) ^ l *
            ((u : QuadNegTwo) * (v : QuadNegTwo)) := by ring
      _ = (pi : QuadNegTwo) ^ k * (pi : QuadNegTwo) ^ l := by rw [huv_val, mul_one]
  obtain ⟨r, hr | hr⟩ := exists_pi_pow_of_dvd_pi_pow hab
  · refine ⟨(r : ℤ) - (k : ℤ), fun x ↦ Or.inl ?_⟩
    have hu_val : (pi : QuadNegTwo) ^ k * (u : QuadNegTwo) = (pi : QuadNegTwo) ^ r :=
      congrArg Subtype.val hr
    have hπk : (u : QuadNegTwo) =
        (if 0 ≤ (r : ℤ) - (k : ℤ) then (pi : QuadNegTwo) ^ ((r : ℤ) - (k : ℤ)).toNat
         else piInv ^ (-((r : ℤ) - (k : ℤ))).toNat) := by
      split_ifs with hsign
      · have hkr : k ≤ r := by omega
        have hnat : ((r : ℤ) - (k : ℤ)).toNat = r - k := by omega
        rw [hnat]
        apply mul_left_cancel₀ (pow_ne_zero k pi_ne_zero)
        rw [hu_val, ← pow_add, Nat.add_sub_of_le hkr]
      · have hrk : r ≤ k := by omega
        have hnat : (-((r : ℤ) - (k : ℤ))).toNat = k - r := by omega
        rw [hnat]
        apply mul_left_cancel₀ (pow_ne_zero k pi_ne_zero)
        rw [hu_val]
        have hsplit : (pi : QuadNegTwo) ^ k =
            (pi : QuadNegTwo) ^ r * (pi : QuadNegTwo) ^ (k - r) := by
          rw [← pow_add, Nat.add_sub_of_le hrk]
        rw [hsplit, mul_assoc, ← mul_pow, pi_mul_piInv, one_pow, mul_one]
    have hex := congrArg Subtype.val (hu x)
    rw [Subring.coe_mul, hπk] at hex
    exact hex
  · refine ⟨(r : ℤ) - (k : ℤ), fun x ↦ Or.inr ?_⟩
    have hu_val : (pi : QuadNegTwo) ^ k * (u : QuadNegTwo) = -((pi : QuadNegTwo) ^ r) :=
      congrArg Subtype.val hr
    have hπk : (u : QuadNegTwo) =
        -(if 0 ≤ (r : ℤ) - (k : ℤ) then (pi : QuadNegTwo) ^ ((r : ℤ) - (k : ℤ)).toNat
         else piInv ^ (-((r : ℤ) - (k : ℤ))).toNat) := by
      split_ifs with hsign
      · have hkr : k ≤ r := by omega
        have hnat : ((r : ℤ) - (k : ℤ)).toNat = r - k := by omega
        rw [hnat]
        apply mul_left_cancel₀ (pow_ne_zero k pi_ne_zero)
        rw [hu_val, mul_neg, ← pow_add, Nat.add_sub_of_le hkr]
      · have hrk : r ≤ k := by omega
        have hnat : (-((r : ℤ) - (k : ℤ))).toNat = k - r := by omega
        rw [hnat]
        apply mul_left_cancel₀ (pow_ne_zero k pi_ne_zero)
        rw [hu_val, mul_neg]
        have hsplit : (pi : QuadNegTwo) ^ k =
            (pi : QuadNegTwo) ^ r * (pi : QuadNegTwo) ^ (k - r) := by
          rw [← pow_add, Nat.add_sub_of_le hrk]
        rw [hsplit, mul_assoc, ← mul_pow, pi_mul_piInv, one_pow, mul_one]
    have hex := congrArg Subtype.val (hu x)
    rw [Subring.coe_mul, hπk] at hex
    exact hex

/-- `quadNegTwoSubring` is not an IC-group. -/
theorem not_isIC_quadNegTwoSubring : ¬ IsIC quadNegTwoSubring := by
  intro hIC
  let C : AddSubgroup quadNegTwoSubring :=
    AddSubgroup.comap quadNegTwoSubring.subtype charEvenSubring.toAddSubgroup
  have hC_char : C.Characteristic := by
    rw [AddSubgroup.characteristic_iff_map_le]
    rintro e _ ⟨x, hxC, rfl⟩
    change (e x : QuadNegTwo) ∈ charEvenSubring
    obtain ⟨m, hm⟩ := addAut_quadNegTwoSubring e
    have hpi_charEven : (pi : QuadNegTwo) ∈ charEvenSubring :=
      ⟨0, ⟨3, 1, by ext <;> simp [coe_pi]⟩⟩
    have hpow_pi : ∀ (n : ℕ) {z : QuadNegTwo}, z ∈ charEvenSubring →
        (pi : QuadNegTwo) ^ n * z ∈ charEvenSubring := fun n z hz ↦
      charEvenSubring.mul_mem (charEvenSubring.pow_mem hpi_charEven n) hz
    have hpow_piInv : ∀ (n : ℕ) {z : QuadNegTwo}, z ∈ charEvenSubring →
        piInv ^ n * z ∈ charEvenSubring := fun n z hz ↦
      charEvenSubring.mul_mem (charEvenSubring.pow_mem piInv_mem_charEvenSubring n) hz
    rcases hm x with hpos | hneg
    · rw [hpos]
      split_ifs
      · exact hpow_pi _ hxC
      · exact hpow_piInv _ hxC
    · rw [hneg, neg_mul]
      refine charEvenSubring.neg_mem ?_
      split_ifs
      · exact hpow_pi _ hxC
      · exact hpow_piInv _ hxC
  have hC_ne_bot : C ≠ ⊥ := by
    intro hbot
    have h1 : (1 : quadNegTwoSubring) ∈ C := charEvenSubring.one_mem
    rw [hbot, AddSubgroup.mem_bot] at h1
    exact one_ne_zero h1
  have hsqrt_mem : (⟨0, 1⟩ : QuadNegTwo) ∈ quadNegTwoSubring :=
    intSubring_le_quadNegTwoSubring ⟨0, 1, rfl⟩
  have hsqrt_not_C : (⟨⟨0, 1⟩, hsqrt_mem⟩ : quadNegTwoSubring) ∉ C := by
    intro hC
    rcases (show (⟨0, 1⟩ : QuadNegTwo) ∈ charEvenSubring from hC) with ⟨k, a, c, hk⟩
    rcases pi_mod2 k with ⟨p, q, hpq⟩
    have him := congrArg im hk
    rw [hpq] at him
    simp only [mul_im] at him
    have him_val : (2 * p + 1 : ℚ) * 1 + (2 * q) * 0 = (2 * c : ℚ) := by
      simpa using him
    have him_simp : ((2 * p + 1 : ℤ) : ℚ) = ((2 * c : ℤ) : ℚ) := by
      push_cast; linarith [him_val]
    have himZ : 2 * p + 1 = 2 * c := Int.cast_injective him_simp
    omega
  have hC_ne_top : C ≠ ⊤ := fun htop ↦ hsqrt_not_C (htop ▸ trivial)
  let twoG := nsmulSubgroup quadNegTwoSubring 2
  have h2_char : twoG.Characteristic := (isFullyInvariant_nsmulSubgroup _ 2).characteristic
  have h2_ne_bot : twoG ≠ ⊥ := by
    intro hbot
    have h2mem : (2 : quadNegTwoSubring) ∈ twoG := ⟨1, by simp⟩
    rw [hbot, AddSubgroup.mem_bot] at h2mem
    have hre := congrArg (fun z : quadNegTwoSubring ↦ (z : QuadNegTwo).re) h2mem
    change (2 : ℚ) = 0 at hre
    norm_num at hre
  have h2_ne_top : twoG ≠ ⊤ := by
    intro htop
    have h1mem : (1 : quadNegTwoSubring) ∈ twoG := htop ▸ trivial
    rcases h1mem with ⟨⟨g, hg⟩, h2g⟩
    have hg_re : g.re = 1 / 2 := by
      have hre := congrArg (fun z : quadNegTwoSubring ↦ (z : QuadNegTwo).re) h2g
      change (2 : ℕ) • g.re = 1 at hre
      rw [nsmul_eq_mul] at hre
      norm_num at hre
      linarith
    have hg_im : g.im = 0 := by
      have him := congrArg (fun z : quadNegTwoSubring ↦ (z : QuadNegTwo).im) h2g
      change (2 : ℕ) • g.im = 0 at him
      rw [nsmul_eq_mul] at him
      norm_num at him
      linarith
    rcases hg with ⟨k, a, b, hkab⟩
    rcases pi_mod2 k with ⟨p, q, hpq⟩
    have hre := congrArg re hkab
    rw [hpq] at hre
    simp only [mul_re, hg_re, hg_im] at hre
    have hodd : ((2 * p + 1 : ℤ) : ℚ) = ((2 * a : ℤ) : ℚ) := by
      push_cast; linarith
    have hoddZ : 2 * p + 1 = 2 * a := Int.cast_injective hodd
    omega
  obtain ⟨e⟩ := hIC.2 C twoG hC_char hC_ne_bot hC_ne_top h2_char h2_ne_bot h2_ne_top
  let mul2 : quadNegTwoSubring ≃+ twoG :=
    AddEquiv.ofBijective
      ({ toFun := fun x ↦ ⟨2 • x, ⟨x, rfl⟩⟩
         map_zero' := Subtype.ext (smul_zero 2)
         map_add' := fun a b ↦ Subtype.ext (smul_add 2 a b) } :
         quadNegTwoSubring →+ twoG)
      ⟨fun a b h ↦ by
        have hv : 2 • (a : QuadNegTwo) = 2 • (b : QuadNegTwo) :=
          congrArg (fun z : twoG ↦ (z.1 : QuadNegTwo)) h
        exact Subtype.ext (IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute (by decide)
          (AddCommute.all _ _) hv),
       by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩⟩
  let eGC : quadNegTwoSubring ≃+ C := mul2.trans e.symm
  let φ : quadNegTwoSubring →+ quadNegTwoSubring :=
    { toFun := fun x ↦ ⟨⟨0, 1⟩, hsqrt_mem⟩ * x
      map_zero' := mul_zero _
      map_add' := mul_add _ }
  let ψ : C →+ C := eGC.toAddMonoidHom.comp (φ.comp eGC.symm.toAddMonoidHom)
  let eC : C ≃+ charEvenSubring :=
    { toFun := fun x ↦ ⟨(x : QuadNegTwo), x.2⟩
      invFun := fun x ↦ ⟨⟨(x : QuadNegTwo), charEvenSubring_le_quadNegTwoSubring x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let ψ' : charEvenSubring →+ charEvenSubring :=
    eC.toAddMonoidHom.comp (ψ.comp eC.symm.toAddMonoidHom)
  obtain ⟨α, hα⟩ := endomorphism_eq_mul_of_subring charEvenSubring
    charEvenSubring_le_quadNegTwoSubring piInv_mem_charEvenSubring
    twoSqrt_mem_charEvenSubring ψ'
  have hφ_sq : ∀ x : quadNegTwoSubring, φ (φ x) = (-2 : ℤ) • x := by
    intro x
    apply Subtype.ext
    ext
    · change (0 * (0 * (x : QuadNegTwo).re - 2 * 1 * (x : QuadNegTwo).im) -
          2 * 1 * (0 * (x : QuadNegTwo).im + 1 * (x : QuadNegTwo).re)) =
        (-2 : ℤ) * (x : QuadNegTwo).re
      push_cast; ring
    · change (0 * (0 * (x : QuadNegTwo).im + 1 * (x : QuadNegTwo).re) +
          1 * (0 * (x : QuadNegTwo).re - 2 * 1 * (x : QuadNegTwo).im)) =
        (-2 : ℤ) * (x : QuadNegTwo).im
      push_cast; ring
  have hψ_sq : ∀ y : C, ψ (ψ y) = (-2 : ℤ) • y := by
    intro y
    have hcomp := hφ_sq (eGC.symm y)
    have h1 := congrArg eGC hcomp
    change eGC (φ (φ (eGC.symm y))) = eGC ((-2 : ℤ) • eGC.symm y) at h1
    rw [map_zsmul, eGC.apply_symm_apply] at h1
    change eGC (φ (eGC.symm (eGC (φ (eGC.symm y))))) = (-2 : ℤ) • y
    rw [eGC.symm_apply_apply]
    exact h1
  have hψ'_sq : ∀ y : charEvenSubring, ψ' (ψ' y) = (-2 : ℤ) • y := by
    intro y
    have hcomp := hψ_sq (eC.symm y)
    have h1 := congrArg eC hcomp
    change eC (ψ (ψ (eC.symm y))) = eC ((-2 : ℤ) • eC.symm y) at h1
    rw [map_zsmul, eC.apply_symm_apply] at h1
    change eC (ψ (eC.symm (eC (ψ (eC.symm y))))) = (-2 : ℤ) • y
    rw [eC.symm_apply_apply]
    exact h1
  have hα_sq := hψ'_sq 1
  rw [hα 1, hα (α * 1), mul_one] at hα_sq
  have hα_val : (α : QuadNegTwo) * (α : QuadNegTwo) = ⟨-2, 0⟩ := by
    have h := congrArg Subtype.val hα_sq
    change (α : QuadNegTwo) * (α : QuadNegTwo) = (-2 : ℤ) • (1 : QuadNegTwo) at h
    rw [h]
    ext <;> simp only [zsmul_re, zsmul_im, one_re, one_im] <;> norm_num
  have hre : (α : QuadNegTwo).re ^ 2 - 2 * (α : QuadNegTwo).im ^ 2 = -2 := by
    have h := congrArg re hα_val
    simp only [mul_re] at h
    linarith
  have him : 2 * (α : QuadNegTwo).re * (α : QuadNegTwo).im = 0 := by
    have h := congrArg im hα_val
    simp only [mul_im] at h
    linarith
  have hre0 : (α : QuadNegTwo).re = 0 := by
    rcases mul_eq_zero.mp him with h | him0
    · linarith
    · exfalso
      rw [him0] at hre
      have hsq : 0 ≤ (α : QuadNegTwo).re ^ 2 := sq_nonneg _
      linarith
  rw [hre0] at hre
  have him_sq : (α : QuadNegTwo).im ^ 2 = 1 := by linarith
  rcases sq_eq_one_iff.mp him_sq with him1 | him_neg1
  · have hmem : (⟨0, 1⟩ : QuadNegTwo) ∈ charEvenSubring := by
      have heq : (α : QuadNegTwo) = ⟨0, 1⟩ := by ext <;> simp [hre0, him1]
      exact heq ▸ α.2
    exact hsqrt_not_C hmem
  · have hmem : (⟨0, 1⟩ : QuadNegTwo) ∈ charEvenSubring := by
      have heq : -(α : QuadNegTwo) = ⟨0, 1⟩ := by ext <;> simp [hre0, him_neg1]
      exact heq ▸ charEvenSubring.neg_mem α.2
    exact hsqrt_not_C hmem

/-- Section 2, Theorem 2.9 (`main.tex:327-328`, retrospection from `[CD4]`): there exists an
IFI-group which is not an IC-group. -/
theorem exists_isIFI_and_not_isIC :
    ∃ (G : Type) (_ : AddCommGroup G), IsIFI G ∧ ¬ IsIC G :=
  ⟨quadNegTwoSubring, inferInstance, isStronglyIFI_quadNegTwoSubring.isIFI,
    not_isIC_quadNegTwoSubring⟩

end MainTheoremExample

end Papers.arxiv_2307_16224
