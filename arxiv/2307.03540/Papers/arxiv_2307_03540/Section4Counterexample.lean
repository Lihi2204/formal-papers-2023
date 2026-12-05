module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Catino, Marzia Mazzotta, Paola
   Stefanelli, "Solutions of the Yang-Baxter equation and strong semilattices of skew braces",
   arXiv:2307.03540, https://arxiv.org/abs/2307.03540, DOI:
   https://doi.org/10.1007/s00009-024-02611-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.WeakBrace.DualExt
public import Papers.arxiv_2307_03540.Section4LeftIdeals

import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.Congruence.Defs

/-!
# Section 4 Counterexample: Endomorphism-Invariant Subsemigroups

Explicit infinite counterexample refuting the unpatched literal statement of Example 2
(`arXiv.tex:818-820`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
showing that without closure under additive inversion or finiteness of $S$, a full
endomorphism-invariant additive subsemigroup of $(S, +)$ need not be a left ideal or strong left
ideal of $S$.

## Main declarations

- `endInvariant_not_strongLeftIdeal_counterexample`: constructs the trivial skew brace $S$ over
  the group $1 + J_1 \subset \mathbb{Z}\langle x, y \rangle / J_9$ and the full
  $\mathrm{End}(S, +)$-invariant additive subsemigroup generated over $\mathbb{N}$ by an $8$-fold
  group commutator $z$, proving that $-z \notin I$ and hence $I$ fails to be a left ideal.
-/

public section

namespace Papers.arxiv_2307_03540

open PaperLib

open scoped commutatorElement

private abbrev FreeBoolAlg := MonoidAlgebra ℤ (FreeMonoid Bool)

private noncomputable def truncSplitPairs (w : FreeMonoid Bool) :
    Finset (FreeMonoid Bool × FreeMonoid Bool) := by
  classical
  exact (Finset.range (w.toList.length + 1)).image fun i ↦
    (FreeMonoid.ofList (w.toList.take i), FreeMonoid.ofList (w.toList.drop i))

private lemma mem_truncSplitPairs {w : FreeMonoid Bool} {p : FreeMonoid Bool × FreeMonoid Bool} :
    p ∈ truncSplitPairs w ↔ p.1 * p.2 = w := by
  classical
  simp only [truncSplitPairs, Finset.mem_image, Finset.mem_range]
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨i, _, rfl⟩
    rw [← FreeMonoid.ofList_append, List.take_append_drop, FreeMonoid.ofList_toList]
  · refine ⟨p.1.toList.length, Nat.lt_succ_of_le ?_, ?_⟩
    · have hl := congrArg (fun x : FreeMonoid Bool ↦ x.toList.length) hp
      simp only [FreeMonoid.toList_mul, List.length_append] at hl
      omega
    · have hl : p.1.toList ++ p.2.toList = w.toList := by
        simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hp
      ext1 <;> simp [← hl]

private lemma truncMul_coeff_eq_sum (f g : FreeBoolAlg) (w : FreeMonoid Bool) :
    (f * g).coeff w = ∑ p ∈ truncSplitPairs w, f.coeff p.1 * g.coeff p.2 :=
  MonoidAlgebra.coeff_mul_antidiag f g w (truncSplitPairs w) mem_truncSplitPairs

private noncomputable def truncCon : RingCon FreeBoolAlg where
  r f g := ∀ w : FreeMonoid Bool, w.toList.length ≤ 8 → f.coeff w = g.coeff w
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h w hw ↦ (h w hw).symm,
    fun h₁ h₂ w hw ↦ (h₁ w hw).trans (h₂ w hw)⟩
  add' h₁ h₂ w hw := by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, h₁ w hw, h₂ w hw]
  mul' {f₁ f₂ g₁ g₂} hf hg w hw := by
    rw [truncMul_coeff_eq_sum, truncMul_coeff_eq_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hmul := mem_truncSplitPairs.mp hp
    have hlen : p.1.toList.length + p.2.toList.length = w.toList.length := by
      simpa [FreeMonoid.toList_mul, List.length_append] using
        congrArg (fun x : FreeMonoid Bool ↦ x.toList.length) hmul
    rw [hf p.1 (by omega), hg p.2 (by omega)]

private abbrev TruncRing := truncCon.Quotient

private noncomputable def rcoeff (w : FreeMonoid Bool) : TruncRing →+ ℤ where
  toFun x := Quot.liftOn x
    (fun f : FreeBoolAlg ↦ if w.toList.length ≤ 8 then f.coeff w else 0) fun f g h ↦ by
      split_ifs with hw
      · exact h w hw
      · rfl
  map_zero' := by
    change (if w.toList.length ≤ 8 then (0 : FreeBoolAlg).coeff w else 0) = 0
    simp
  map_add' x y := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep x
    obtain ⟨g, rfl⟩ := Quotient.exists_rep y
    change (if w.toList.length ≤ 8 then (f + g).coeff w else 0) = _
    split_ifs <;> simp

private lemma rcoeff_mk' (w : FreeMonoid Bool) (f : FreeBoolAlg) :
    rcoeff w (truncCon.mk' f) = if w.toList.length ≤ 8 then f.coeff w else 0 := rfl

private lemma truncRing_ext {x y : TruncRing}
    (h : ∀ w : FreeMonoid Bool, w.toList.length ≤ 8 → rcoeff w x = rcoeff w y) : x = y := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep x
  obtain ⟨g, rfl⟩ := Quotient.exists_rep y
  refine (truncCon.eq (a := f) (b := g)).mpr fun w hw ↦ ?_
  have hfg := h w hw
  change rcoeff w (truncCon.mk' f) = rcoeff w (truncCon.mk' g) at hfg
  rw [rcoeff_mk', rcoeff_mk'] at hfg
  split_ifs at hfg
  exact hfg

private def inFil (k : ℕ) (r : TruncRing) : Prop :=
  ∀ w : FreeMonoid Bool, w.toList.length < k → rcoeff w r = 0

private lemma inFil_zero_deg (r : TruncRing) : inFil 0 r :=
  fun _ hw ↦ absurd hw (Nat.not_lt_zero _)

private lemma inFil_zero (k : ℕ) : inFil k 0 := fun w _ ↦ map_zero (rcoeff w)

private lemma inFil_neg {k : ℕ} {r : TruncRing} (hr : inFil k r) : inFil k (-r) :=
  fun w hw ↦ by rw [map_neg, hr w hw, neg_zero]

private lemma inFil_add {k : ℕ} {r₁ r₂ : TruncRing} (h₁ : inFil k r₁) (h₂ : inFil k r₂) :
    inFil k (r₁ + r₂) :=
  fun w hw ↦ by rw [map_add, h₁ w hw, h₂ w hw, add_zero]

private lemma inFil_sub {k : ℕ} {r₁ r₂ : TruncRing} (h₁ : inFil k r₁) (h₂ : inFil k r₂) :
    inFil k (r₁ - r₂) :=
  fun w hw ↦ by rw [map_sub, h₁ w hw, h₂ w hw, sub_zero]

private lemma inFil_zsmul {k : ℕ} (c : ℤ) {r : TruncRing} (hr : inFil k r) :
    inFil k (c • r) :=
  fun w hw ↦ by rw [map_zsmul, hr w hw, smul_zero]

private lemma inFil_mono {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) {r : TruncRing} (hr : inFil k₁ r) :
    inFil k₂ r :=
  fun w hw ↦ hr w (lt_of_lt_of_le hw hk)

private lemma inFil_nine_eq_zero {r : TruncRing} (hr : inFil 9 r) : r = 0 :=
  truncRing_ext fun w hw ↦ (hr w (by omega)).trans (map_zero (rcoeff w)).symm

private lemma inFil_mul {i j : ℕ} {r₁ r₂ : TruncRing} (h₁ : inFil i r₁) (h₂ : inFil j r₂) :
    inFil (i + j) (r₁ * r₂) := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep r₁
  obtain ⟨g, rfl⟩ := Quotient.exists_rep r₂
  intro w hw
  change rcoeff w (truncCon.mk' (f * g)) = 0
  rw [rcoeff_mk']
  split_ifs with hw8
  · rw [truncMul_coeff_eq_sum]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hmul := mem_truncSplitPairs.mp hp
    have hlen : p.1.toList.length + p.2.toList.length = w.toList.length := by
      simpa [FreeMonoid.toList_mul, List.length_append] using
        congrArg (fun x : FreeMonoid Bool ↦ x.toList.length) hmul
    by_cases hp1 : p.1.toList.length < i
    · have h0 : f.coeff p.1 = 0 := by
        have := h₁ p.1 hp1
        change rcoeff p.1 (truncCon.mk' f) = 0 at this
        rw [rcoeff_mk'] at this
        split_ifs at this with h8
        · exact this
        · exact absurd (by omega : p.1.toList.length ≤ 8) h8
      rw [h0, zero_mul]
    · have hp2 : p.2.toList.length < j := by omega
      have h0 : g.coeff p.2 = 0 := by
        have := h₂ p.2 hp2
        change rcoeff p.2 (truncCon.mk' g) = 0 at this
        rw [rcoeff_mk'] at this
        split_ifs at this with h8
        · exact this
        · exact absurd (by omega : p.2.toList.length ≤ 8) h8
      rw [h0, mul_zero]
  · rfl

private lemma inFil_pow {k : ℕ} {r : TruncRing} (hr : inFil k r) (n : ℕ) :
    inFil (n * k) (r ^ n) := by
  induction n with
  | zero => simp [inFil_zero_deg]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact inFil_mul ih hr

private structure FilGroup where
  val : TruncRing
  prop : inFil 1 val

private lemma filGroup_ext {a b : FilGroup} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

private noncomputable def filInvVal (r : TruncRing) : TruncRing :=
  ∑ k ∈ Finset.Ico 1 9, (-r) ^ k

private lemma inFil_filInvVal {r : TruncRing} (hr : inFil 1 r) : inFil 1 (filInvVal r) := by
  intro w hw
  rw [filInvVal, map_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  exact inFil_mono hk1 (by simpa using inFil_pow (inFil_neg hr) k) w hw

private lemma fil_inv_mul_eq {r : TruncRing} (hr : inFil 1 r) :
    (1 + filInvVal r) * (1 + r) = 1 := by
  have hsum : 1 + filInvVal r = ∑ k ∈ Finset.range 9, (-r) ^ k := by
    rw [filInvVal, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 9),
      pow_zero]
  have hpow9 : (-r) ^ 9 = 0 := inFil_nine_eq_zero (by simpa using inFil_pow (inFil_neg hr) 9)
  rw [hsum, mul_add, mul_one, Finset.sum_mul]
  have hshift : (∑ k ∈ Finset.range 9, (-r) ^ k * r) =
      -(∑ k ∈ Finset.range 9, (-r) ^ (k + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]; simp
  rw [hshift, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun k ↦ (-r) ^ k) 9, pow_zero, hpow9, sub_zero]

private noncomputable instance instGroupFilGroup : Group FilGroup where
  one := ⟨0, inFil_zero 1⟩
  mul a b := ⟨a.val + b.val + a.val * b.val,
    inFil_add (inFil_add a.prop b.prop) (inFil_mono (by omega) (inFil_mul a.prop b.prop))⟩
  inv a := ⟨filInvVal a.val, inFil_filInvVal a.prop⟩
  mul_assoc a b c := filGroup_ext <| by
    change (a.val + b.val + a.val * b.val) + c.val + (a.val + b.val + a.val * b.val) * c.val =
      a.val + (b.val + c.val + b.val * c.val) + a.val * (b.val + c.val + b.val * c.val)
    simp only [add_mul, mul_add, mul_assoc]
    abel
  one_mul a := filGroup_ext <| by
    change 0 + a.val + 0 * a.val = a.val
    rw [zero_add, zero_mul, add_zero]
  mul_one a := filGroup_ext <| by
    change a.val + 0 + a.val * 0 = a.val
    rw [add_zero, mul_zero, add_zero]
  inv_mul_cancel a := filGroup_ext <| by
    have hL := fil_inv_mul_eq a.prop
    have hsub : (1 + filInvVal a.val) * (1 + a.val) - 1 =
        filInvVal a.val + a.val + filInvVal a.val * a.val := by
      simp only [add_mul, mul_add, one_mul, mul_one]; abel
    change filInvVal a.val + a.val + filInvVal a.val * a.val = 0
    rw [← hsub, hL, sub_self]

private lemma filGroup_one_val : (1 : FilGroup).val = 0 := rfl

private lemma filGroup_mul_val (a b : FilGroup) :
    (a * b).val = a.val + b.val + a.val * b.val := rfl

private lemma fil_commutator_bound {i j : ℕ} {a b : FilGroup}
    (ha : inFil i a.val) (hb : inFil j b.val) :
    inFil (i + j) ⁅a, b⁆.val ∧
      inFil (i + j + 1) (⁅a, b⁆.val - (a.val * b.val - b.val * a.val)) := by
  let c : FilGroup := ⁅a, b⁆
  have hgrp : c * b * a = a * b := by
    dsimp [c]; rw [commutatorElement_def]; group
  have hval := congrArg FilGroup.val hgrp
  simp only [filGroup_mul_val] at hval
  have heq : c.val - (a.val * b.val - b.val * a.val) =
      -(c.val * (b.val + a.val + b.val * a.val)) := by
    have h1 := congrArg (· - (b.val + a.val + b.val * a.val)) hval
    have hL : (c.val + b.val + c.val * b.val) + a.val +
        (c.val + b.val + c.val * b.val) * a.val - (b.val + a.val + b.val * a.val) =
        c.val + c.val * (b.val + a.val + b.val * a.val) := by
      simp only [add_mul, mul_add, mul_assoc]; abel
    have hR : a.val + b.val + a.val * b.val - (b.val + a.val + b.val * a.val) =
        a.val * b.val - b.val * a.val := by abel
    rw [hL, hR] at h1
    rw [← h1]; abel
  have hlin : inFil (i + j) (a.val * b.val - b.val * a.val) :=
    inFil_sub (inFil_mul ha hb) (by rw [add_comm]; exact inFil_mul hb ha)
  have hrem : inFil 1 (b.val + a.val + b.val * a.val) :=
    inFil_add (inFil_add b.prop a.prop) (inFil_mono (by omega) (inFil_mul b.prop a.prop))
  have hstep : ∀ k ≤ i + j, inFil k c.val := by
    intro k
    induction k with
    | zero => intro _; exact inFil_zero_deg _
    | succ k ih =>
      intro hk
      have hc_eq : c.val = (a.val * b.val - b.val * a.val) -
          c.val * (b.val + a.val + b.val * a.val) := by
        nth_rw 1 [sub_eq_iff_eq_add.mp heq]
        rw [add_comm, ← sub_eq_add_neg]
      rw [hc_eq]
      exact inFil_sub (inFil_mono hk hlin) (inFil_mul (ih (by omega)) hrem)
  have hc_deg : inFil (i + j) c.val := hstep (i + j) le_rfl
  exact ⟨hc_deg, heq ▸ inFil_neg (inFil_mul hc_deg hrem)⟩

private lemma inFil_lie_approx {i j : ℕ} {p p₁ q q₁ : TruncRing}
    (hp : inFil i p) (hp₁ : inFil i p₁) (hdp : inFil (i + 1) (p - p₁))
    (hq : inFil j q) (hq₁ : inFil j q₁) (hdq : inFil (j + 1) (q - q₁)) :
    inFil (i + j + 1) ((p * q - q * p) - (p₁ * q₁ - q₁ * p₁)) := by
  have heq : (p * q - q * p) - (p₁ * q₁ - q₁ * p₁) =
      ((p - p₁) * q + p₁ * (q - q₁)) - ((q - q₁) * p + q₁ * (p - p₁)) := by
    simp only [sub_mul, mul_sub]; abel
  rw [heq]
  have h1 : inFil (i + j + 1) ((p - p₁) * q) := inFil_mono (by omega) (inFil_mul hdp hq)
  have h2 : inFil (i + j + 1) (p₁ * (q - q₁)) := inFil_mono (by omega) (inFil_mul hp₁ hdq)
  have h3 : inFil (i + j + 1) ((q - q₁) * p) := inFil_mono (by omega) (inFil_mul hdq hp)
  have h4 : inFil (i + j + 1) (q₁ * (p - p₁)) := inFil_mono (by omega) (inFil_mul hq₁ hdp)
  exact inFil_sub (inFil_add h1 h2) (inFil_add h3 h4)

private lemma fil_comm_approx {i j : ℕ} {a b : FilGroup} {p₁ q₁ : TruncRing}
    (ha : inFil i a.val) (hp₁ : inFil i p₁) (hdp : inFil (i + 1) (a.val - p₁))
    (hb : inFil j b.val) (hq₁ : inFil j q₁) (hdq : inFil (j + 1) (b.val - q₁)) :
    inFil (i + j) ⁅a, b⁆.val ∧ inFil (i + j + 1) (⁅a, b⁆.val - (p₁ * q₁ - q₁ * p₁)) := by
  obtain ⟨hc1, hc2⟩ := fil_commutator_bound ha hb
  have hlie := inFil_lie_approx ha hp₁ hdp hb hq₁ hdq
  have heq : ⁅a, b⁆.val - (p₁ * q₁ - q₁ * p₁) =
      (⁅a, b⁆.val - (a.val * b.val - b.val * a.val)) +
        ((a.val * b.val - b.val * a.val) - (p₁ * q₁ - q₁ * p₁)) := by abel
  exact ⟨hc1, heq ▸ inFil_add hc2 hlie⟩

private lemma lie_linear2 (α β γ δ : ℤ) (A B : TruncRing) :
    (α • A + β • B) * (γ • A + δ • B) - (γ • A + δ • B) * (α • A + β • B) =
      (α * δ - β * γ) • (A * B - B * A) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, smul_sub]
  rw [mul_comm γ α, mul_comm δ β, mul_comm γ β, mul_comm δ α]
  simp only [sub_smul]
  abel

private def xWord : FreeMonoid Bool := FreeMonoid.of false
private def yWord : FreeMonoid Bool := FreeMonoid.of true
private noncomputable def xAlg : FreeBoolAlg := MonoidAlgebra.single xWord 1
private noncomputable def yAlg : FreeBoolAlg := MonoidAlgebra.single yWord 1
private noncomputable def uAlg : FreeBoolAlg := xAlg * yAlg - yAlg * xAlg
private noncomputable def u1Alg : FreeBoolAlg := xAlg * uAlg - uAlg * xAlg
private noncomputable def u2Alg : FreeBoolAlg := yAlg * uAlg - uAlg * yAlg
private noncomputable def wAlg : FreeBoolAlg := u1Alg * u2Alg - u2Alg * u1Alg
private noncomputable def zAlg : FreeBoolAlg := uAlg * wAlg - wAlg * uAlg

private noncomputable def X_ring : TruncRing := truncCon.mk' xAlg
private noncomputable def Y_ring : TruncRing := truncCon.mk' yAlg
private noncomputable def uBar : TruncRing := X_ring * Y_ring - Y_ring * X_ring
private noncomputable def u1Bar : TruncRing := X_ring * uBar - uBar * X_ring
private noncomputable def u2Bar : TruncRing := Y_ring * uBar - uBar * Y_ring
private noncomputable def wBar : TruncRing := u1Bar * u2Bar - u2Bar * u1Bar
private noncomputable def zBar : TruncRing := uBar * wBar - wBar * uBar

private lemma inFil_single_one {b : Bool} :
    inFil 1 (truncCon.mk' (MonoidAlgebra.single (FreeMonoid.of b) 1)) := by
  classical
  intro w hw
  have hlen0 : w.toList.length = 0 := by omega
  have hne : FreeMonoid.of b ≠ w := by
    intro heq
    have := congrArg (fun x : FreeMonoid Bool ↦ x.toList.length) heq
    simp [FreeMonoid.toList_of, hlen0] at this
  rw [rcoeff_mk']
  split_ifs with h8
  · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exact absurd h hne
    · rfl
  · omega

private lemma inFil_X_ring : inFil 1 X_ring := inFil_single_one
private lemma inFil_Y_ring : inFil 1 Y_ring := inFil_single_one
private lemma inFil_uBar : inFil 2 uBar :=
  inFil_sub (inFil_mul inFil_X_ring inFil_Y_ring) (inFil_mul inFil_Y_ring inFil_X_ring)
private lemma inFil_u1Bar : inFil 3 u1Bar :=
  inFil_sub (inFil_mul inFil_X_ring inFil_uBar) (inFil_mul inFil_uBar inFil_X_ring)
private lemma inFil_u2Bar : inFil 3 u2Bar :=
  inFil_sub (inFil_mul inFil_Y_ring inFil_uBar) (inFil_mul inFil_uBar inFil_Y_ring)

private noncomputable def xFil : FilGroup := ⟨X_ring, inFil_X_ring⟩
private noncomputable def yFil : FilGroup := ⟨Y_ring, inFil_Y_ring⟩
private noncomputable def zFil : FilGroup :=
  let u := ⁅xFil, yFil⁆
  ⁅u, ⁅⁅xFil, u⁆, ⁅yFil, u⁆⁆⁆

private lemma rcoeff_X_x : rcoeff xWord X_ring = 1 := by
  rw [X_ring, rcoeff_mk']
  split_ifs with h8
  · rw [xAlg, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · simp [xWord, FreeMonoid.toList_of] at h8

private lemma rcoeff_Y_x : rcoeff xWord Y_ring = 0 := by
  classical
  rw [Y_ring, rcoeff_mk']
  split_ifs with h8
  · rw [yAlg, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exact absurd (congrArg FreeMonoid.toList h) (by decide)
    · rfl
  · simp [xWord, FreeMonoid.toList_of] at h8

private lemma rcoeff_X_y : rcoeff yWord X_ring = 0 := by
  classical
  rw [X_ring, rcoeff_mk']
  split_ifs with h8
  · rw [xAlg, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exact absurd (congrArg FreeMonoid.toList h) (by decide)
    · rfl
  · simp [yWord, FreeMonoid.toList_of] at h8

private lemma rcoeff_Y_y : rcoeff yWord Y_ring = 1 := by
  rw [Y_ring, rcoeff_mk']
  split_ifs with h8
  · rw [yAlg, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · simp [yWord, FreeMonoid.toList_of] at h8

private lemma fil_decomp (a : FilGroup) :
    inFil 2 (a.val - (rcoeff xWord a.val • X_ring + rcoeff yWord a.val • Y_ring)) := by
  intro w hw
  have hsub : rcoeff w (a.val - (rcoeff xWord a.val • X_ring + rcoeff yWord a.val • Y_ring)) =
      rcoeff w a.val - (rcoeff xWord a.val * rcoeff w X_ring +
        rcoeff yWord a.val * rcoeff w Y_ring) := by
    simp only [map_sub, map_add, map_zsmul, smul_eq_mul]
  rw [hsub]
  rcases w with ⟨l⟩
  rcases l with _ | ⟨b, l⟩
  · have ha0 := a.prop (FreeMonoid.ofList []) (by simp)
    have hX0 := inFil_X_ring (FreeMonoid.ofList []) (by simp)
    have hY0 := inFil_Y_ring (FreeMonoid.ofList []) (by simp)
    rw [ha0, hX0, hY0]; ring
  · rcases l with _ | ⟨_, _⟩
    · cases b
      · have hx : FreeMonoid.ofList [false] = xWord := rfl
        rw [hx, rcoeff_X_x, rcoeff_Y_x]; ring
      · have hy : FreeMonoid.ofList [true] = yWord := rfl
        rw [hy, rcoeff_X_y, rcoeff_Y_y]; ring
    · simp only [List.length_cons] at hw; omega

private lemma fil_comm_eight_fold (a b : FilGroup) :
    inFil 8 ⁅⁅a, b⁆, ⁅⁅a, ⁅a, b⁆⁆, ⁅b, ⁅a, b⁆⁆⁆⁆.val ∧
      ⁅⁅a, b⁆, ⁅⁅a, ⁅a, b⁆⁆, ⁅b, ⁅a, b⁆⁆⁆⁆.val =
        ((rcoeff xWord a.val * rcoeff yWord b.val -
          rcoeff yWord a.val * rcoeff xWord b.val) ^ 4) • zBar := by
  set α := rcoeff xWord a.val
  set β := rcoeff yWord a.val
  set γ := rcoeff xWord b.val
  set δ := rcoeff yWord b.val
  set D := α * δ - β * γ
  set u := ⁅a, b⁆
  let a₁ : TruncRing := α • X_ring + β • Y_ring
  let b₁ : TruncRing := γ • X_ring + δ • Y_ring
  have ha₁ : inFil 1 a₁ := inFil_add (inFil_zsmul α inFil_X_ring) (inFil_zsmul β inFil_Y_ring)
  have hb₁ : inFil 1 b₁ := inFil_add (inFil_zsmul γ inFil_X_ring) (inFil_zsmul δ inFil_Y_ring)
  obtain ⟨hu_deg, hu_err⟩ := fil_comm_approx a.prop ha₁ (fil_decomp a) b.prop hb₁ (fil_decomp b)
  have hDu : a₁ * b₁ - b₁ * a₁ = D • uBar := lie_linear2 α β γ δ X_ring Y_ring
  rw [hDu] at hu_err
  have hstep3 : ∀ (c : FilGroup) (ξ η : ℤ),
      ξ = rcoeff xWord c.val → η = rcoeff yWord c.val →
      inFil 3 ⁅c, u⁆.val ∧ inFil 4 (⁅c, u⁆.val - ((D * ξ) • u1Bar + (D * η) • u2Bar)) := by
    intro c ξ η rfl rfl
    let c₁ : TruncRing := rcoeff xWord c.val • X_ring + rcoeff yWord c.val • Y_ring
    have hc₁ : inFil 1 c₁ :=
      inFil_add (inFil_zsmul _ inFil_X_ring) (inFil_zsmul _ inFil_Y_ring)
    obtain ⟨hdeg, herr⟩ :=
      fil_comm_approx c.prop hc₁ (fil_decomp c) hu_deg (inFil_zsmul D inFil_uBar) hu_err
    have hid : c₁ * (D • uBar) - (D • uBar) * c₁ =
        (D * rcoeff xWord c.val) • u1Bar + (D * rcoeff yWord c.val) • u2Bar := by
      simp only [c₁, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
        u1Bar, u2Bar, smul_sub]
      rw [mul_comm (rcoeff xWord c.val) D, mul_comm (rcoeff yWord c.val) D]
      abel
    exact ⟨hdeg, hid ▸ herr⟩
  obtain ⟨hu1_deg, hu1_err⟩ := hstep3 a α β rfl rfl
  obtain ⟨hu2_deg, hu2_err⟩ := hstep3 b γ δ rfl rfl
  let w₁p : TruncRing := (D * α) • u1Bar + (D * β) • u2Bar
  let w₂p : TruncRing := (D * γ) • u1Bar + (D * δ) • u2Bar
  have hw1p : inFil 3 w₁p :=
    inFil_add (inFil_zsmul _ inFil_u1Bar) (inFil_zsmul _ inFil_u2Bar)
  have hw2p : inFil 3 w₂p :=
    inFil_add (inFil_zsmul _ inFil_u1Bar) (inFil_zsmul _ inFil_u2Bar)
  obtain ⟨hw_deg, hw_err⟩ := fil_comm_approx hu1_deg hw1p hu1_err hu2_deg hw2p hu2_err
  have hw_id : w₁p * w₂p - w₂p * w₁p = (D ^ 3) • wBar := by
    dsimp [w₁p, w₂p]
    rw [lie_linear2 (D * α) (D * β) (D * γ) (D * δ) u1Bar u2Bar]
    have hcoeff : (D * α) * (D * δ) - (D * β) * (D * γ) = D ^ 3 := by
      dsimp [D]; ring
    rw [hcoeff]; rfl
  rw [hw_id] at hw_err
  have hwBar : inFil 6 wBar :=
    inFil_sub (inFil_mul inFil_u1Bar inFil_u2Bar) (inFil_mul inFil_u2Bar inFil_u1Bar)
  obtain ⟨hz_deg, hz_err⟩ := fil_comm_approx hu_deg (inFil_zsmul D inFil_uBar) hu_err
    hw_deg (inFil_zsmul (D ^ 3) hwBar) hw_err
  have hz_id : (D • uBar) * ((D ^ 3) • wBar) - ((D ^ 3) • wBar) * (D • uBar) =
      (D ^ 4) • zBar := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, zBar]
    have hD4 : D * D ^ 3 = D ^ 4 := by ring
    have hD4' : D ^ 3 * D = D ^ 4 := by ring
    rw [hD4, hD4']
  rw [hz_id] at hz_err
  exact ⟨hz_deg, sub_eq_zero.mp (inFil_nine_eq_zero hz_err)⟩

private lemma zFil_val_eq : zFil.val = zBar := by
  have h := (fil_comm_eight_fold xFil yFil).2
  change zFil.val = _ at h
  have hx1 : rcoeff xWord xFil.val = 1 := rcoeff_X_x
  have hx2 : rcoeff yWord xFil.val = 0 := rcoeff_X_y
  have hy1 : rcoeff xWord yFil.val = 0 := rcoeff_Y_x
  have hy2 : rcoeff yWord yFil.val = 1 := rcoeff_Y_y
  rw [hx1, hx2, hy1, hy2] at h
  simpa using h

private lemma inFil_zFil : inFil 8 zFil.val := (fil_comm_eight_fold xFil yFil).1

private lemma zFil_pow_val (n : ℕ) : (zFil ^ n).val = n • zFil.val := by
  induction n with
  | zero => simp [filGroup_one_val]
  | succ n ih =>
    rw [pow_succ, filGroup_mul_val, ih, succ_nsmul]
    have hmul : (n • zFil.val) * zFil.val = 0 := inFil_nine_eq_zero <|
      inFil_mono (by omega) (inFil_mul (inFil_zsmul n inFil_zFil) inFil_zFil)
    rw [hmul, add_zero]

private lemma fil_hom_zFil_pow (φ : FilGroup →* FilGroup) : ∃ k : ℕ, φ zFil = zFil ^ k := by
  have hz : φ zFil =
      let u := ⁅φ xFil, φ yFil⁆
      ⁅u, ⁅⁅φ xFil, u⁆, ⁅φ yFil, u⁆⁆⁆ := by
    change φ ⁅⁅xFil, yFil⁆, ⁅⁅xFil, ⁅xFil, yFil⁆⁆, ⁅yFil, ⁅xFil, yFil⁆⁆⁆⁆ = _
    simp only [map_commutatorElement]
  obtain ⟨_, hval⟩ := fil_comm_eight_fold (φ xFil) (φ yFil)
  set D := rcoeff xWord (φ xFil).val * rcoeff yWord (φ yFil).val -
    rcoeff yWord (φ xFil).val * rcoeff xWord (φ yFil).val
  have hpow : D ^ 4 = ((D.natAbs ^ 4 : ℕ) : ℤ) := by
    have hsq : (D.natAbs : ℤ) ^ 2 = D ^ 2 := Int.natAbs_sq D
    calc D ^ 4 = (D ^ 2) ^ 2 := by ring
      _ = ((D.natAbs : ℤ) ^ 2) ^ 2 := by rw [hsq]
      _ = ((D.natAbs ^ 4 : ℕ) : ℤ) := by push_cast; ring
  refine ⟨D.natAbs ^ 4, filGroup_ext ?_⟩
  rw [hz, hval, ← zFil_val_eq, zFil_pow_val, hpow, natCast_zsmul]

private lemma truncCon_mk'_zAlg : truncCon.mk' zAlg = zBar := by
  dsimp [zAlg, wAlg, u1Alg, u2Alg, uAlg, zBar, wBar, u1Bar, u2Bar, uBar, X_ring, Y_ring]

private def isHomog (d : ℕ) (f : FreeBoolAlg) : Prop :=
  ∀ w : FreeMonoid Bool, w.toList.length ≠ d → f.coeff w = 0

private lemma isHomog_single {w₀ : FreeMonoid Bool} {d : ℕ} (hw : w₀.toList.length = d)
    (c : ℤ) : isHomog d (MonoidAlgebra.single w₀ c) := by
  classical
  intro w hne
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with heq
  · exact absurd (heq ▸ hw) hne
  · rfl

private lemma isHomog_sub {d : ℕ} {f g : FreeBoolAlg} (hf : isHomog d f) (hg : isHomog d g) :
    isHomog d (f - g) := fun w hw ↦ by
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, hf w hw, hg w hw, sub_zero]

private lemma isHomog_mul {d₁ d₂ : ℕ} {f g : FreeBoolAlg}
    (hf : isHomog d₁ f) (hg : isHomog d₂ g) : isHomog (d₁ + d₂) (f * g) := by
  intro w hw
  rw [truncMul_coeff_eq_sum]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hmul := mem_truncSplitPairs.mp hp
  have hlen : p.1.toList.length + p.2.toList.length = w.toList.length := by
    simpa [FreeMonoid.toList_mul, List.length_append] using
      congrArg (fun x : FreeMonoid Bool ↦ x.toList.length) hmul
  by_cases hp1 : p.1.toList.length = d₁
  · have hp2 : p.2.toList.length ≠ d₂ := by omega
    rw [hg p.2 hp2, mul_zero]
  · rw [hf p.1 hp1, zero_mul]

private lemma mul_coeff_of_isHomog {d₁ : ℕ} {f : FreeBoolAlg}
    (hf : isHomog d₁ f) (g : FreeBoolAlg) (w : FreeMonoid Bool) :
    (f * g).coeff w = f.coeff (FreeMonoid.ofList (w.toList.take d₁)) *
      g.coeff (FreeMonoid.ofList (w.toList.drop d₁)) := by
  let p₀ : FreeMonoid Bool × FreeMonoid Bool :=
    (FreeMonoid.ofList (w.toList.take d₁), FreeMonoid.ofList (w.toList.drop d₁))
  rw [truncMul_coeff_eq_sum]
  refine Finset.sum_eq_single p₀ (fun p hp hne ↦ ?_) fun hnot ↦ ?_
  · have hmul := mem_truncSplitPairs.mp hp
    by_cases hp1 : p.1.toList.length = d₁
    · exfalso; apply hne
      have hl : p.1.toList ++ p.2.toList = w.toList := by
        simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hmul
      refine Prod.ext (FreeMonoid.ext_iff.mpr ?_) (FreeMonoid.ext_iff.mpr ?_)
      · dsimp only [p₀]; rw [← hl, ← hp1, List.take_left]
      · dsimp only [p₀]; rw [← hl, ← hp1, List.drop_left]
    · rw [hf p.1 hp1, zero_mul]
  · exfalso; apply hnot
    exact mem_truncSplitPairs.mpr
      (by rw [← FreeMonoid.ofList_append, List.take_append_drop, FreeMonoid.ofList_toList])

private lemma zAlg_coeff_witness :
    zAlg.coeff (FreeMonoid.ofList [false, false, true, true, false, true, false, true]) = -2 := by
  classical
  have hxH : isHomog 1 xAlg := isHomog_single (by simp [xWord]) 1
  have hyH : isHomog 1 yAlg := isHomog_single (by simp [yWord]) 1
  have huH : isHomog 2 uAlg := isHomog_sub (isHomog_mul hxH hyH) (isHomog_mul hyH hxH)
  have hu1H : isHomog 3 u1Alg := isHomog_sub (isHomog_mul hxH huH) (isHomog_mul huH hxH)
  have hu2H : isHomog 3 u2Alg := isHomog_sub (isHomog_mul hyH huH) (isHomog_mul huH hyH)
  have hwH : isHomog 6 wAlg := isHomog_sub (isHomog_mul hu1H hu2H) (isHomog_mul hu2H hu1H)
  have hxC_f : xAlg.coeff (FreeMonoid.ofList [false]) = 1 := by
    change (MonoidAlgebra.single xWord 1).coeff xWord = 1
    rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have hxC_t : xAlg.coeff (FreeMonoid.ofList [true]) = 0 := by
    rw [xAlg, MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right_iff]
    intro h; exact absurd (congrArg FreeMonoid.toList h) (by decide)
  have hyC_f : yAlg.coeff (FreeMonoid.ofList [false]) = 0 := by
    rw [yAlg, MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right_iff]
    intro h; exact absurd (congrArg FreeMonoid.toList h) (by decide)
  have hyC_t : yAlg.coeff (FreeMonoid.ofList [true]) = 1 := by
    change (MonoidAlgebra.single yWord 1).coeff yWord = 1
    rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have hu_ff : uAlg.coeff (FreeMonoid.ofList [false, false]) = 0 := by
    dsimp only [uAlg]
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      mul_coeff_of_isHomog hxH, mul_coeff_of_isHomog hyH]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    rw [hxC_f, hyC_f]; ring
  have hu_ft : uAlg.coeff (FreeMonoid.ofList [false, true]) = 1 := by
    dsimp only [uAlg]
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      mul_coeff_of_isHomog hxH, mul_coeff_of_isHomog hyH]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    rw [hxC_f, hyC_t, hyC_f, hxC_t]; ring
  have hu_tf : uAlg.coeff (FreeMonoid.ofList [true, false]) = -1 := by
    dsimp only [uAlg]
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      mul_coeff_of_isHomog hxH, mul_coeff_of_isHomog hyH]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    rw [hxC_t, hyC_f, hyC_t, hxC_f]; ring
  have hu1_fft : u1Alg.coeff (FreeMonoid.ofList [false, false, true]) = 1 := by
    dsimp only [u1Alg]
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      mul_coeff_of_isHomog hxH, mul_coeff_of_isHomog huH]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    rw [hxC_f, hu_ft, hu_ff, hxC_t]; ring
  have hu2_fft : u2Alg.coeff (FreeMonoid.ofList [false, false, true]) = 0 := by
    dsimp only [u2Alg]
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      mul_coeff_of_isHomog hyH, mul_coeff_of_isHomog huH]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    rw [hyC_f, hu_ff, hyC_t]; ring
  have hu2_tft : u2Alg.coeff (FreeMonoid.ofList [true, false, true]) = 2 := by
    dsimp only [u2Alg]
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      mul_coeff_of_isHomog hyH, mul_coeff_of_isHomog huH]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    rw [hyC_t, hu_ft, hu_tf]; ring
  have hw_val : wAlg.coeff (FreeMonoid.ofList [false, false, true, true, false, true]) = 2 := by
    dsimp only [wAlg]
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      mul_coeff_of_isHomog hu1H, mul_coeff_of_isHomog hu2H]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    rw [hu1_fft, hu2_tft, hu2_fft]; ring
  dsimp only [zAlg]
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    mul_coeff_of_isHomog huH, mul_coeff_of_isHomog hwH]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  rw [hu_ff, hw_val, hu_ft]; ring

/-- Counterexample refuting the unpatched literal statement of Example 2 (`arXiv.tex:818-820`):
there exist an infinite dual weak brace $S$ (constructed as the trivial skew brace over the
unit group $1 + J_1 \subset \mathbb{Z}\langle x, y \rangle / J_9$) and a full additive
subsemigroup $I = \{n \cdot z \mid n \in \mathbb{N}\}$ invariant under every endomorphism
$\varphi \in \mathrm{End}(S, +)$ that is not closed under negation and hence is neither a left
ideal nor a strong left ideal of $S$. -/
theorem endInvariant_not_strongLeftIdeal_counterexample :
    ∃ (S : Type) (_ : WeakLeftBrace S), WeakLeftBrace.IsDual S ∧
      ∃ I : Set S,
        InverseSemigroup.idempotents S ⊆ I ∧
        (∀ ⦃a b : S⦄, a ∈ I → b ∈ I → a + b ∈ I) ∧
        (∀ φ : AddHom S S, ∀ ⦃x : S⦄, x ∈ I → φ x ∈ I) ∧
        ¬ IsStrongLeftIdeal I ∧ ¬ IsLeftIdeal I ∧ ¬ (∀ ⦃a : S⦄, a ∈ I → -a ∈ I) := by
  let S := SkewLeftBrace.AsWeakBrace (TrivialSkewLeftBrace (Additive FilGroup))
  let zS : S := ⟨TrivialSkewLeftBrace.ofAdd (Additive.ofMul zFil)⟩
  let I : Set S := {g : S | ∃ n : ℕ, g = n • zS}
  refine ⟨S, inferInstance, SkewLeftBrace.AsWeakBrace.isDual _, I, ?_, ?_, ?_, ?_⟩
  · intro e he
    have he1 : e = 0 := by
      have hm := InverseSemigroup.mem_idempotents_iff.mp he
      have hmul : e * e = e * 1 := hm.trans (mul_one e).symm
      have hev : e.val = 1 := mul_left_cancel (congrArg SkewLeftBrace.AsWeakBrace.val hmul)
      exact SkewLeftBrace.AsWeakBrace.ext (hev.trans SkewLeftBrace.one_eq_zero)
    exact ⟨0, he1.trans (zero_nsmul zS).symm⟩
  · rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + n, (add_nsmul zS m n).symm⟩
  · rintro ψ _ ⟨n, rfl⟩
    have h0 : ψ 0 = 0 := by
      have hsum : ψ 0 + ψ 0 = 0 + ψ 0 := by rw [← map_add, add_zero, zero_add]
      exact add_right_cancel hsum
    let φ : FilGroup →* FilGroup :=
      { toFun := fun g ↦ (ψ ⟨TrivialSkewLeftBrace.ofAdd (Additive.ofMul g)⟩).val.toAdd.toMul
        map_one' := by
          have : (⟨TrivialSkewLeftBrace.ofAdd (Additive.ofMul (1 : FilGroup))⟩ : S) = 0 := rfl
          rw [this, h0]; rfl
        map_mul' := fun g₁ g₂ ↦ by
          change (ψ (⟨TrivialSkewLeftBrace.ofAdd (Additive.ofMul g₁)⟩ +
            ⟨TrivialSkewLeftBrace.ofAdd (Additive.ofMul g₂)⟩)).val.toAdd.toMul = _
          rw [map_add]; rfl }
    obtain ⟨k, hk⟩ := fil_hom_zFil_pow φ
    have hns : ∀ m : ℕ, (m • zS).val.toAdd.toMul = zFil ^ m := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [succ_nsmul]
        change (m • zS).val.toAdd.toMul * zFil = zFil ^ (m + 1)
        rw [ih]; exact (pow_succ zFil m).symm
    have hψz : ψ zS = k • zS :=
      SkewLeftBrace.AsWeakBrace.ext <| TrivialSkewLeftBrace.ext <|
        Additive.toMul.injective (hk.trans (hns k).symm)
    have hψn : ∀ m : ℕ, ψ (m • zS) = (m * k) • zS := fun m ↦ by
      induction m with
      | zero => simp [h0]
      | succ m ih => rw [succ_nsmul, map_add, ih, hψz, Nat.succ_mul, add_nsmul]
    exact ⟨n * k, hψn n⟩
  · have hneg : ¬ (∀ ⦃a : S⦄, a ∈ I → -a ∈ I) := by
      intro hinv
      obtain ⟨n, hn⟩ := hinv ⟨1, (one_nsmul zS).symm⟩
      have hzero : (n + 1) • zS = 0 := by
        rw [add_nsmul, one_nsmul, ← hn, neg_add_cancel]
      have hpow : zFil ^ (n + 1) = 1 := by
        have hv : ((n + 1) • zS).val.toAdd.toMul = (0 : S).val.toAdd.toMul :=
          congrArg (fun g : S ↦ g.val.toAdd.toMul) hzero
        have hns : ((n + 1) • zS).val.toAdd.toMul = zFil ^ (n + 1) := by
          clear hzero hn hv
          induction (n + 1) with
          | zero => rfl
          | succ m ih =>
            rw [succ_nsmul]
            change (m • zS).val.toAdd.toMul * zFil = zFil ^ (m + 1)
            rw [ih]; exact (pow_succ zFil m).symm
        exact hns.symm.trans hv
      have hval : ((n + 1 : ℕ) • zBar) = 0 := by
        have := congrArg FilGroup.val hpow
        rwa [zFil_pow_val, filGroup_one_val, zFil_val_eq] at this
      let w₂ := FreeMonoid.ofList [false, false, true, true, false, true, false, true]
      have hcoeff : rcoeff w₂ ((n + 1 : ℕ) • zBar) = 0 := by rw [hval, map_zero]
      rw [map_nsmul, nsmul_eq_mul, ← truncCon_mk'_zAlg, rcoeff_mk'] at hcoeff
      split_ifs at hcoeff with h8
      · rw [zAlg_coeff_witness] at hcoeff; omega
      · exact absurd (by decide : w₂.toList.length ≤ 8) h8
    refine ⟨fun hS ↦ hneg (AddInverseSemigroup.isAddInverseSubsemigroup_iff.mp
        (isLeftIdeal_iff.mp (isStrongLeftIdeal_iff.mp hS).1).2.1).2,
      fun hL ↦ hneg (AddInverseSemigroup.isAddInverseSubsemigroup_iff.mp
        (isLeftIdeal_iff.mp hL).2.1).2,
      hneg⟩

end Papers.arxiv_2307_03540
