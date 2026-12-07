module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zohreh Aliabadi, Cem Güneri, Tekgül
   Kalaycı, "On the hull and complementarity of one generator quasi-cyclic codes and
   four-circulant codes", arXiv:2307.05449 (v2), https://arxiv.org/abs/2307.05449. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05449.OneGeneratorQC
import Mathlib.FieldTheory.Finite.Basic

/-!
# Example 3.8 Minimum Distance Verification (`arXiv:2307.05449v2`)

Helper proofs verifying the exact minimum Hamming distances of the four double-circulant codes in
Example 3.8 (`Section 3, p. 8`):
- `q = 4, m = 9`: `d = 7` for both `[18, 9, 7]_4` codes (`a₁` and `a₂`),
- `q = 5, m = 8`: `d = 7` for `a₁` (`[16, 8, 7]_5`) and `d = 6` for `a₂` (`[16, 8, 6]_5`).
-/

public section

namespace Papers.arxiv_2307_05449

open Polynomial Matrix Submodule

section Ex38MinDistComputable

private inductive F4 : Type
  | z0 | o1 | alp | alp2
  deriving DecidableEq

private def F4.add : F4 → F4 → F4
  | .z0, x | x, .z0 => x
  | .o1, .o1 | .alp, .alp | .alp2, .alp2 => .z0
  | .o1, .alp | .alp, .o1 => .alp2
  | .o1, .alp2 | .alp2, .o1 => .alp
  | .alp, .alp2 | .alp2, .alp => .o1

private def F4.mul : F4 → F4 → F4
  | .z0, _ | _, .z0 => .z0
  | .o1, x | x, .o1 => x
  | .alp, .alp => .alp2 | .alp2, .alp2 => .alp | .alp, .alp2 | .alp2, .alp => .o1

private def F4.inv : F4 → F4
  | .z0 => .z0
  | .o1 => .o1
  | .alp => .alp2
  | .alp2 => .alp

private instance : Zero F4 := ⟨.z0⟩
private instance : One F4 := ⟨.o1⟩
private instance : Add F4 := ⟨F4.add⟩
private instance : Mul F4 := ⟨F4.mul⟩
private instance : Neg F4 := ⟨id⟩
private instance : Inv F4 := ⟨F4.inv⟩

private instance : CommRing F4 where
  add := F4.add
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero := .z0
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := nsmulRec
  neg := id
  sub := F4.add
  sub_eq_add_neg _ _ := rfl
  zsmul := zsmulRec
  neg_add_cancel a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  mul := F4.mul
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := .o1
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

private instance : Field F4 where
  inv := F4.inv
  exists_pair_ne := ⟨.z0, .o1, by decide⟩
  inv_zero := rfl
  mul_inv_cancel a ha := by
    cases a
    · exact absurd rfl ha
    · rfl
    · rfl
    · rfl
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

private def allN (n : ℕ) (p : ℕ → Bool) : Bool := Fin.foldl n (fun acc i ↦ acc && p i.1) true
private def f4Nz : ℕ → F4 | 0 => .o1 | 1 => .alp | _ => .alp2
private def cm9F4 (u v : ℕ → F4) (k : ℕ) : F4 :=
  Fin.foldl 9 (fun acc i ↦ acc + u i.1 * v ((9 + k - i.1) % 9)) .z0
private def wt9F4 (u : ℕ → F4) : ℕ :=
  Fin.foldl 9 (fun acc i ↦ if u i.1 == .z0 then acc else acc + 1) 0
private def u2F4n (i : ℕ) (c : F4) (k : ℕ) : F4 :=
  if k == 0 then .o1 else if k == i then c else .z0
private def u3F4n (i1 i2 : ℕ) (c1 c2 : F4) (k : ℕ) : F4 :=
  if k == 0 then .o1 else if k == i1 then c1 else if k == i2 then c2 else .z0

private def a1_4n : ℕ → F4
  | 0 | 1 | 3 => .o1 | 6 | 7 | 8 => .alp2 | _ => .z0
private def b1_4n : ℕ → F4
  | 0 | 4 | 6 | 7 => .alp2 | 1 | 2 | 3 => .alp | 5 => .o1 | _ => .z0
private def a2_4n : ℕ → F4
  | 0 | 2 | 3 => .alp2 | 1 | 4 => .alp | 5 | 6 | 7 => .o1 | _ => .z0
private def b2_4n : ℕ → F4
  | 0 | 6 => .alp2 | 1 | 2 | 3 => .o1 | 5 | 7 | 8 => .alp | _ => .z0
private def u2_4n : ℕ → F4 | 0 | 8 => .o1 | 7 => .alp | _ => .z0

private def checkU2F4 (a : ℕ → F4) (minW : ℕ) : Bool :=
  (1 + wt9F4 a >= minW) &&
  (allN 8 fun i ↦ allN 3 fun c ↦ 2 + wt9F4 (cm9F4 (u2F4n (i + 1) (f4Nz c)) a) >= minW)
private def checkU3F4 (a : ℕ → F4) (minW : ℕ) : Bool :=
  allN 8 fun i1 ↦ allN 8 fun i2 ↦
    if i1 < i2 then allN 3 fun c1 ↦ allN 3 fun c2 ↦
      3 + wt9F4 (cm9F4 (u3F4n (i1 + 1) (i2 + 1) (f4Nz c1) (f4Nz c2)) a) >= minW
    else true

private theorem ex38_q4_decide :
    (allN 9 fun k ↦ cm9F4 a1_4n b1_4n k == (if k == 0 then .o1 else .z0)) = true ∧
    (allN 9 fun k ↦ cm9F4 a2_4n b2_4n k == (if k == 0 then .o1 else .z0)) = true ∧
    wt9F4 a1_4n = 6 ∧ wt9F4 u2_4n + wt9F4 (cm9F4 u2_4n a2_4n) = 7 ∧
    checkU2F4 a1_4n 7 = true ∧ checkU3F4 a1_4n 7 = true ∧ checkU2F4 b1_4n 7 = true ∧
    checkU2F4 a2_4n 7 = true ∧ checkU3F4 a2_4n 7 = true ∧ checkU2F4 b2_4n 7 = true := by decide

private def a1_5n : ℕ → ℕ | 0 => 2 | 1 => 3 | 2 | 6 | 7 => 4 | 3 => 1 | _ => 0
private def b1_5n : ℕ → ℕ | 0 => 2 | 1 | 3 => 3 | 2 | 6 => 4 | 5 => 1 | _ => 0
private def k1_5n : ℕ → ℕ | 0 | 4 => 3 | 1 | 5 => 4 | 2 | 6 => 2 | 3 | 7 => 1 | _ => 0
private def a2_5n : ℕ → ℕ | 0 | 5 | 6 | 7 => 4 | 3 => 2 | _ => 0
private def b2_5n : ℕ → ℕ | 0 | 4 | 5 => 3 | 1 | 2 | 7 => 1 | _ => 0

private def cm8Z5 (u v : ℕ → ℕ) (k : ℕ) : ℕ :=
  (Fin.foldl 8 (fun acc i ↦ acc + u i.1 * v ((8 + k - i.1) % 8)) 0) % 5
private def wt8Z5 (u : ℕ → ℕ) : ℕ :=
  Fin.foldl 8 (fun acc i ↦ if u i.1 % 5 == 0 then acc else acc + 1) 0
private def u2Z5n (i c k : ℕ) : ℕ := if k == 0 then 1 else if k == i then c else 0
private def u3Z5n (i1 i2 c1 c2 k : ℕ) : ℕ :=
  if k == 0 then 1 else if k == i1 then c1 else if k == i2 then c2 else 0

private def checkU2Z5 (a : ℕ → ℕ) (minW : ℕ) : Bool :=
  (1 + wt8Z5 a >= minW) &&
  (allN 7 fun i ↦ allN 4 fun c ↦ 2 + wt8Z5 (cm8Z5 (u2Z5n (i + 1) (c + 1)) a) >= minW)
private def checkU3Z5 (a : ℕ → ℕ) (minW : ℕ) : Bool :=
  allN 7 fun i1 ↦ allN 7 fun i2 ↦
    if i1 < i2 then allN 4 fun c1 ↦ allN 4 fun c2 ↦
      3 + wt8Z5 (cm8Z5 (u3Z5n (i1 + 1) (i2 + 1) (c1 + 1) (c2 + 1)) a) >= minW
    else true
private def checkB1Z5 : Bool :=
  allN 7 fun i ↦ allN 4 fun c ↦
    if (1 + (c + 1) * ((2 ^ (i + 1)) % 5)) % 5 == 0 then
      allN 5 fun t ↦
        2 + wt8Z5 (fun k ↦ (cm8Z5 (u2Z5n (i + 1) (c + 1)) b1_5n k + t * k1_5n k) % 5) >= 7
    else true

private theorem ex38_q5_decide :
    wt8Z5 a1_5n = 6 ∧ wt8Z5 a2_5n = 5 ∧ wt8Z5 k1_5n = 8 ∧
    (allN 8 fun k ↦ cm8Z5 a1_5n b1_5n k == ((if k == 0 then 1 else 0) + k1_5n k) % 5) = true ∧
    (allN 8 fun j ↦ allN 8 fun k ↦
      cm8Z5 (fun r ↦ if r == j then 1 else 0) k1_5n k ==
        (2 * cm8Z5 (fun r ↦ if r == j then 1 else 0) k1_5n 0 * k1_5n k) % 5) = true ∧
    (allN 8 fun r ↦ allN 8 fun i ↦ k1_5n ((i + r) % 8) == (2 * k1_5n r * k1_5n i) % 5) = true ∧
    (allN 8 fun k ↦ cm8Z5 a2_5n b2_5n k == (if k == 0 then 1 else 0)) = true ∧
    checkU2Z5 a1_5n 7 = true ∧ checkU3Z5 a1_5n 7 = true ∧ checkB1Z5 = true ∧
    checkU2Z5 a2_5n 6 = true ∧ checkU2Z5 b2_5n 6 = true := by decide

end Ex38MinDistComputable

noncomputable section

private def circMul {R : Type*} [CommSemiring R] {m : ℕ} (u v : Fin m → R) : Fin m → R :=
  fun k ↦ ∑ i : Fin m, u i * v (k - i)

private lemma circMul_add_left {R : Type*} [CommSemiring R] {m : ℕ} (u₁ u₂ v : Fin m → R) :
    circMul (u₁ + u₂) v = circMul u₁ v + circMul u₂ v := by
  ext k; simp [circMul, add_mul, Finset.sum_add_distrib]

private lemma circMul_add_right {R : Type*} [CommSemiring R] {m : ℕ} (u v₁ v₂ : Fin m → R) :
    circMul u (v₁ + v₂) = circMul u v₁ + circMul u v₂ := by
  ext k; simp [circMul, mul_add, Finset.sum_add_distrib]

private lemma circMul_smul_left {R : Type*} [CommSemiring R] {m : ℕ} (r : R) (u v : Fin m → R) :
    circMul (r • u) v = r • circMul u v := by
  ext k; simp [circMul, Finset.mul_sum, mul_assoc]

private lemma sum_fin8 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin 8, f i.1 = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  have hu : (Finset.univ : Finset (Fin 8)) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  rw [hu]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [show (0 : Fin 8).1 = 0 from rfl, show (1 : Fin 8).1 = 1 from rfl,
    show (2 : Fin 8).1 = 2 from rfl, show (3 : Fin 8).1 = 3 from rfl,
    show (4 : Fin 8).1 = 4 from rfl, show (5 : Fin 8).1 = 5 from rfl,
    show (6 : Fin 8).1 = 6 from rfl, show (7 : Fin 8).1 = 7 from rfl, add_assoc]

private lemma sum_fin9 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin 9, f i.1 = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  have hu : (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [hu]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [show (0 : Fin 9).1 = 0 from rfl, show (1 : Fin 9).1 = 1 from rfl,
    show (2 : Fin 9).1 = 2 from rfl, show (3 : Fin 9).1 = 3 from rfl,
    show (4 : Fin 9).1 = 4 from rfl, show (5 : Fin 9).1 = 5 from rfl,
    show (6 : Fin 9).1 = 6 from rfl, show (7 : Fin 9).1 = 7 from rfl,
    show (8 : Fin 9).1 = 8 from rfl, add_assoc]

private lemma toRm_codewordToPoly_mul {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
    (u v : Fin m → R) :
    toRm m (TauCeti.codewordToPoly u * TauCeti.codewordToPoly v) =
      toRm m (TauCeti.codewordToPoly (circMul u v)) := by
  have hc : ∀ w : Fin m → R,
      toRm m (TauCeti.codewordToPoly w) = ∑ i : Fin m, (w i) • toRm m (X ^ i.1) := by
    intro w; change toRm m (∑ i : Fin m, monomial i.1 (w i)) = _
    simp only [map_sum, ← C_mul_X_pow_eq_monomial, toRm_C_mul]
  rw [map_mul, hc u, hc v, hc, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← map_mul (toRm m), ← pow_add]
  have hmod : ∀ i j : Fin m,
      toRm m (X ^ (i.1 + j.1) : R[X]) = toRm m (X ^ ((i.1 + j.1) % m) : R[X]) :=
    fun i j ↦ toRm_X_pow_mod (i.1 + j.1)
  simp_rw [hmod]
  have hre : ∀ i : Fin m,
      (∑ j : Fin m, (u i * v j) • toRm m (X ^ ((i.1 + j.1) % m) : R[X])) =
        ∑ k : Fin m, (u i * v (k - i)) • toRm m (X ^ k.1 : R[X]) := by
    intro i; refine Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun j ↦ ?_)
    have hm : (i.1 + j.1) % m = (i + j).1 := by simp [Fin.val_add]
    change (u i * v j) • toRm m (X ^ ((i.1 + j.1) % m) : R[X]) =
      (u i * v (i + j - i)) • toRm m (X ^ (i + j).1 : R[X])
    rw [hm, add_sub_cancel_left]
  simp_rw [hre]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_smul.symm

private lemma circMul_assoc {R : Type*} [CommRing R] {m : ℕ} [NeZero m] (u v w : Fin m → R) :
    circMul (circMul u v) w = circMul u (circMul v w) := by
  apply (TauCeti.cyclicQuotLinearEquiv R m).injective
  change toRm m (TauCeti.codewordToPoly (circMul (circMul u v) w)) =
    toRm m (TauCeti.codewordToPoly (circMul u (circMul v w)))
  have lhs : toRm m (TauCeti.codewordToPoly (circMul (circMul u v) w)) =
      toRm m (TauCeti.codewordToPoly u) * toRm m (TauCeti.codewordToPoly v) *
        toRm m (TauCeti.codewordToPoly w) := by
    rw [← toRm_codewordToPoly_mul, map_mul, ← toRm_codewordToPoly_mul, map_mul]
  have rhs : toRm m (TauCeti.codewordToPoly (circMul u (circMul v w))) =
      toRm m (TauCeti.codewordToPoly u) * (toRm m (TauCeti.codewordToPoly v) *
        toRm m (TauCeti.codewordToPoly w)) := by
    rw [← toRm_codewordToPoly_mul, map_mul, ← toRm_codewordToPoly_mul, map_mul]
  rw [lhs, rhs, mul_assoc]

private lemma circMul_comm {R : Type*} [CommRing R] {m : ℕ} [NeZero m] (u v : Fin m → R) :
    circMul u v = circMul v u := by
  apply (TauCeti.cyclicQuotLinearEquiv R m).injective
  change toRm m (TauCeti.codewordToPoly (circMul u v)) =
    toRm m (TauCeti.codewordToPoly (circMul v u))
  rw [← toRm_codewordToPoly_mul, ← toRm_codewordToPoly_mul, mul_comm]

private lemma circMul_e0_left {R : Type*} [CommSemiring R] {m : ℕ} [NeZero m] (v : Fin m → R) :
    circMul (fun i : Fin m ↦ if i.1 = 0 then (1 : R) else 0) v = v := by
  ext k; unfold circMul
  rw [Finset.sum_eq_single (0 : Fin m)]
  · simp
  · intro i _ hi0
    have hi0' : i.1 ≠ 0 := fun e ↦ hi0 (Fin.ext e)
    simp [hi0']
  · intro h; exact absurd (Finset.mem_univ 0) h

private lemma circMul_eq_of_mem_dc {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {aVec : Fin m → F} {c : Fin m × Fin 2 → F}
    (hc : c ∈ oneGenQCCode m ![1, TauCeti.codewordToPoly aVec]) :
    (fun i : Fin m ↦ c (i, 1)) = circMul (fun i : Fin m ↦ c (i, 0)) aVec := by
  rw [mem_oneGenQCCode_iff] at hc; rcases hc with ⟨f, rfl⟩
  apply (TauCeti.cyclicQuotLinearEquiv F m).injective
  change qcPolyEquiv F m 2
      ((qcPolyEquiv F m 2).symm (fun i ↦ toRm m (f * ![1, TauCeti.codewordToPoly aVec] i))) 1 =
    toRm m (TauCeti.codewordToPoly (circMul _ aVec))
  rw [(qcPolyEquiv F m 2).apply_symm_apply, ← toRm_codewordToPoly_mul]
  have h0 : TauCeti.cyclicQuotLinearEquiv F m
      (fun i ↦ (qcPolyEquiv F m 2).symm
        (fun j ↦ toRm m (f * ![1, TauCeti.codewordToPoly aVec] j)) (i, 0)) = toRm m f := by
    change qcPolyEquiv F m 2
      ((qcPolyEquiv F m 2).symm (fun j ↦ toRm m (f * ![1, TauCeti.codewordToPoly aVec] j))) 0 = _
    rw [(qcPolyEquiv F m 2).apply_symm_apply]; simp
  change toRm m (f * TauCeti.codewordToPoly aVec) =
    toRm m (TauCeti.codewordToPoly _ * TauCeti.codewordToPoly aVec)
  rw [map_mul, map_mul, ← h0]; rfl

private lemma mem_dc_of_eq_circMul {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {aVec : Fin m → F} {c : Fin m × Fin 2 → F}
    (hc : (fun i : Fin m ↦ c (i, 1)) = circMul (fun i : Fin m ↦ c (i, 0)) aVec) :
    c ∈ oneGenQCCode m ![1, TauCeti.codewordToPoly aVec] := by
  rw [mem_oneGenQCCode_iff]
  refine ⟨TauCeti.codewordToPoly (fun i : Fin m ↦ c (i, 0)), ?_⟩
  apply (qcPolyEquiv F m 2).injective; rw [(qcPolyEquiv F m 2).apply_symm_apply]
  ext j; fin_cases j
  · simp [qcPolyEquiv_apply]
  · change toRm m (TauCeti.codewordToPoly (fun i ↦ c (i, 1))) =
      toRm m (TauCeti.codewordToPoly (fun i ↦ c (i, 0)) * TauCeti.codewordToPoly aVec)
    have hc' := congrArg (TauCeti.cyclicQuotLinearEquiv F m) hc
    change toRm m (TauCeti.codewordToPoly (fun i ↦ c (i, 1))) =
      toRm m (TauCeti.codewordToPoly (circMul (fun i ↦ c (i, 0)) aVec)) at hc'
    rw [hc', ← toRm_codewordToPoly_mul]

private lemma hammingNorm_prod_fin2 {F : Type*} [Ring F] [DecidableEq F] {m : ℕ}
    (c : Fin m × Fin 2 → F) :
    hammingNorm c = hammingNorm (fun i ↦ c (i, 0)) + hammingNorm (fun i ↦ c (i, 1)) := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_two,
    Finset.sum_add_distrib]

private lemma hammingNorm_eq_card_filter {R : Type*} [Zero R] [DecidableEq R] {m : ℕ}
    (u : Fin m → R) :
    hammingNorm u = (Finset.univ.filter (fun i : Fin m ↦ u i ≠ 0)).card := by
  rw [hammingNorm, Finset.card_filter]

private lemma hammingNorm_smul {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    {c : F} (hc : c ≠ 0) (u : Fin m → F) :
    hammingNorm (c • u) = hammingNorm u := by
  simp only [hammingNorm_eq_card_filter]; congr 1; ext i
  simp [Pi.smul_apply, smul_eq_mul, hc]

private lemma hammingNorm_u1 {R : Type*} [Zero R] [DecidableEq R] {m : ℕ} [NeZero m]
    (u : Fin m → R) {c : R} (hc : c ≠ 0) (hu : ∀ k : Fin m, u k = if k.1 = 0 then c else 0) :
    hammingNorm u = 1 := by
  rw [hammingNorm_eq_card_filter,
    show Finset.univ.filter (fun k : Fin m ↦ u k ≠ 0) = {0} from by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hu]
      split_ifs with h0
      · exact ⟨fun _ ↦ Fin.ext h0, fun _ ↦ hc⟩
      · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd (congrArg Fin.val h) h0⟩,
    Finset.card_singleton]

private lemma hammingNorm_u2 {F : Type*} [Field F] [DecidableEq F] {m : ℕ} [NeZero m]
    (u : Fin m → F) {i : Fin m} (hi : i ≠ 0) {c : F} (hc : c ≠ 0)
    (hu : ∀ k : Fin m, u k = if k.1 = 0 then 1 else if k.1 = i.1 then c else 0) :
    hammingNorm u = 2 := by
  rw [hammingNorm_eq_card_filter,
    show Finset.univ.filter (fun k : Fin m ↦ u k ≠ 0) = {0, i} from by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hu]
      split_ifs with hk0 hki
      · exact ⟨fun _ ↦ Or.inl (Fin.ext hk0), fun _ ↦ one_ne_zero⟩
      · exact ⟨fun _ ↦ Or.inr (Fin.ext hki), fun _ ↦ hc⟩
      · exact ⟨fun h ↦ absurd rfl h,
          fun h ↦ h.elim (fun e ↦ absurd (congrArg Fin.val e) hk0)
            (fun e ↦ absurd (congrArg Fin.val e) hki)⟩,
    Finset.card_insert_of_notMem (by simp [hi.symm]), Finset.card_singleton]

private lemma hammingNorm_u3 {F : Type*} [Field F] [DecidableEq F] {m : ℕ} [NeZero m]
    (u : Fin m → F) {i₁ i₂ : Fin m} (h1 : 0 < i₁.1) (h2 : i₁.1 < i₂.1) {c₁ c₂ : F}
    (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (hu : ∀ k : Fin m, u k =
      if k.1 = 0 then 1 else if k.1 = i₁.1 then c₁ else if k.1 = i₂.1 then c₂ else 0) :
    hammingNorm u = 3 := by
  have hi1 : i₁ ≠ 0 := fun e ↦ by subst e; simp at h1
  have hi2 : i₂ ≠ 0 := fun e ↦ by subst e; simp at h2
  have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by omega)
  rw [hammingNorm_eq_card_filter,
    show Finset.univ.filter (fun k : Fin m ↦ u k ≠ 0) = {0, i₁, i₂} from by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hu]
      split_ifs with h0 h1k h2k
      · exact ⟨fun _ ↦ Or.inl (Fin.ext h0), fun _ ↦ one_ne_zero⟩
      · exact ⟨fun _ ↦ Or.inr (Or.inl (Fin.ext h1k)), fun _ ↦ hc1⟩
      · exact ⟨fun _ ↦ Or.inr (Or.inr (Fin.ext h2k)), fun _ ↦ hc2⟩
      · exact ⟨fun h ↦ absurd rfl h, fun h ↦ by
          rcases h with e | e | e
          · exact absurd (congrArg Fin.val e) h0
          · exact absurd (congrArg Fin.val e) h1k
          · exact absurd (congrArg Fin.val e) h2k⟩,
    Finset.card_insert_of_notMem (by simp [hi1.symm, hi2.symm]),
    Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]

private lemma hammingNorm_rotScale {F : Type*} [Field F] [DecidableEq F] {m : ℕ} [NeZero m]
    (r : Fin m) {s : F} (hs : s ≠ 0) (u : Fin m → F) :
    hammingNorm (fun i : Fin m ↦ s * u (i + r)) = hammingNorm u := by
  simp only [hammingNorm_eq_card_filter]
  refine Finset.card_bij (fun i _ ↦ i + r) ?_ (fun _ _ _ _ ↦ add_right_cancel) ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact right_ne_zero_of_mul hi
  · intro j hj; refine ⟨j - r, ?_, sub_add_cancel j r⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [sub_add_cancel]; exact mul_ne_zero hs hj

private lemma circMul_rotScale {F : Type*} [Field F] {m : ℕ} [NeZero m] (r : Fin m) (s : F)
    {u v a : Fin m → F} (hv : v = circMul u a) :
    (fun k : Fin m ↦ s * v (k + r)) = circMul (fun i : Fin m ↦ s * u (i + r)) a := by
  ext k; rw [hv]; simp only [circMul, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight r) _ _ (fun i ↦ ?_)
  change s * (u i * a (k + r - i)) = s * u (i - r + r) * a (k - (i - r))
  rw [sub_add_cancel, show k - (i - r) = k + r - i by abel, mul_assoc]

private lemma eq_u2_or_u3_of_hammingNorm_le_three {F : Type*} [Field F] [DecidableEq F]
    {m : ℕ} [NeZero m] {u : Fin m → F} (hu0 : u 0 = 1) (hw : hammingNorm u ≤ 3) :
    (∀ k : Fin m, u k = if k.1 = 0 then 1 else 0) ∨
    (∃ i : Fin m, ∃ c : F, i ≠ 0 ∧ c ≠ 0 ∧
      ∀ k : Fin m, u k = if k.1 = 0 then 1 else if k.1 = i.1 then c else 0) ∨
    (∃ i₁ i₂ : Fin m, ∃ c₁ c₂ : F, 0 < i₁.1 ∧ i₁.1 < i₂.1 ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
      ∀ k : Fin m, u k =
        if k.1 = 0 then 1 else if k.1 = i₁.1 then c₁ else if k.1 = i₂.1 then c₂ else 0) := by
  let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ u i ≠ 0)
  have hS0 : (0 : Fin m) ∈ S := by simp [S, hu0]
  have hScard : S.card = hammingNorm u := (hammingNorm_eq_card_filter u).symm
  have herase : (S.erase 0).card + 1 = S.card := Finset.card_erase_add_one hS0
  have he_le : (S.erase 0).card ≤ 2 := by rw [hScard] at herase; omega
  rcases Nat.le_succ_iff.mp he_le with he_le1 | he_eq2
  · rcases Nat.le_succ_iff.mp he_le1 with he0 | he1
    · left; have h0 := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero he0); intro k
      split_ifs with hk
      · rw [show k = 0 from Fin.ext hk, hu0]
      · have hnk : k ∉ S := fun hm ↦ by
          have := h0 ▸ Finset.mem_erase.mpr ⟨fun e ↦ hk (by simp [e]), hm⟩; simp at this
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnk
        exact hnk
    · right; left; obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp he1
      have hi_mem := Finset.mem_erase.mp (hi_eq.symm ▸ Finset.mem_singleton_self i)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
      refine ⟨i, u i, hi_mem.1, hi_mem.2, fun k ↦ ?_⟩
      split_ifs with hk0 hki
      · rw [show k = 0 from Fin.ext hk0, hu0]
      · rw [show k = i from Fin.ext hki]
      · have hnk : k ∉ S := fun hm ↦ by
          have := hi_eq ▸ Finset.mem_erase.mpr ⟨fun e ↦ hk0 (by simp [e]), hm⟩
          rw [Finset.mem_singleton] at this; exact hki (congrArg Fin.val this)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnk
        exact hnk
  · right; right; obtain ⟨j₁, j₂, hjne, hj_eq⟩ := Finset.card_eq_two.mp he_eq2
    have hmem : ∀ j, j ∈ ({j₁, j₂} : Finset (Fin m)) → j ≠ 0 ∧ u j ≠ 0 := fun j hj ↦ by
      rw [← hj_eq, Finset.mem_erase] at hj; simpa [S] using hj
    have hj1 := hmem j₁ (by simp); have hj2 := hmem j₂ (by simp)
    suffices h : ∀ (i₁ i₂ : Fin m), i₁.1 < i₂.1 → i₁ ≠ 0 → i₂ ≠ 0 → u i₁ ≠ 0 → u i₂ ≠ 0 →
        S.erase 0 = {i₁, i₂} → ∃ (a b : Fin m) (c₁ c₂ : F),
          0 < a.1 ∧ a.1 < b.1 ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ ∀ k : Fin m, u k =
            if k.1 = 0 then 1 else if k.1 = a.1 then c₁ else if k.1 = b.1 then c₂ else 0 by
      rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hlt
      · exact h j₁ j₂ hlt hj1.1 hj2.1 hj1.2 hj2.2 hj_eq
      · exact absurd (Fin.ext heq) hjne
      · rw [Finset.pair_comm] at hj_eq; exact h j₂ j₁ hlt hj2.1 hj1.1 hj2.2 hj1.2 hj_eq
    intro i₁ i₂ h12 hi1 hi2 hui1 hui2 hs_eq
    refine ⟨i₁, i₂, u i₁, u i₂, Nat.pos_of_ne_zero (fun e ↦ hi1 (Fin.ext e)), h12, hui1, hui2,
      fun k ↦ ?_⟩
    split_ifs with hk0 hk1 hk2
    · rw [show k = 0 from Fin.ext hk0, hu0]
    · rw [show k = i₁ from Fin.ext hk1]
    · rw [show k = i₂ from Fin.ext hk2]
    · have hnk : k ∉ S := fun hm ↦ by
        have := hs_eq ▸ Finset.mem_erase.mpr ⟨fun e ↦ hk0 (by simp [e]), hm⟩
        rw [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.elim (fun e ↦ hk1 (congrArg Fin.val e)) (fun e ↦ hk2 (congrArg Fin.val e))
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnk
      exact hnk

private lemma eq_u2_of_hammingNorm_le_two {F : Type*} [Field F] [DecidableEq F]
    {m : ℕ} [NeZero m] {u : Fin m → F} (hu0 : u 0 = 1) (hw : hammingNorm u ≤ 2) :
    (∀ k : Fin m, u k = if k.1 = 0 then 1 else 0) ∨
    (∃ i : Fin m, ∃ c : F, i ≠ 0 ∧ c ≠ 0 ∧
      ∀ k : Fin m, u k = if k.1 = 0 then 1 else if k.1 = i.1 then c else 0) := by
  rcases eq_u2_or_u3_of_hammingNorm_le_three hu0 (by omega) with h | h |
      ⟨i₁, i₂, c₁, c₂, h1, h2, hc1, hc2, hfun⟩
  · exact Or.inl h
  · exact Or.inr h
  · have h3 := hammingNorm_u3 u h1 h2 hc1 hc2 hfun
    omega

private def f4ToF {F : Type*} [Field F] (h2F : (2 : F) = 0) {α : F}
    (hαF : α ^ 2 + α + 1 = 0) : F4 →+* F where
  toFun | .z0 => 0 | .o1 => 1 | .alp => α | .alp2 => α ^ 2
  map_one' := rfl
  map_mul' x y := by
    have hα3 : α ^ 3 = 1 := by
      have : α ^ 3 - 1 = (α - 1) * (α ^ 2 + α + 1) := by ring
      rw [hαF, mul_zero, sub_eq_zero] at this; exact this
    have hα4 : α ^ 4 = α := by
      calc α ^ 4 = α ^ 3 * α := by ring
        _ = α := by rw [hα3, one_mul]
    have hmul : ∀ a b : F4, (match F4.mul a b with
        | .z0 => (0 : F) | .o1 => 1 | .alp => α | .alp2 => α ^ 2) =
        (match a with | .z0 => (0 : F) | .o1 => 1 | .alp => α | .alp2 => α ^ 2) *
        (match b with | .z0 => (0 : F) | .o1 => 1 | .alp => α | .alp2 => α ^ 2) := by
      intro a b; cases a <;> cases b <;> dsimp [F4.mul]
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · ring
      · calc (1 : F) = α ^ 3 := hα3.symm
          _ = α * α ^ 2 := by ring
      · simp
      · simp
      · calc (1 : F) = α ^ 3 := hα3.symm
          _ = α ^ 2 * α := by ring
      · calc α = α ^ 4 := hα4.symm
          _ = α ^ 2 * α ^ 2 := by ring
    exact hmul x y
  map_zero' := rfl
  map_add' x y := by
    have hadd : ∀ z : F, z + z = 0 := fun z ↦ by
      calc z + z = 2 * z := (two_mul z).symm
        _ = 0 := by rw [h2F, zero_mul]
    have hα2 : α ^ 2 = α + 1 := by
      calc α ^ 2 = α ^ 2 + (α + α) + (1 + 1) := by rw [hadd α, hadd 1, add_zero, add_zero]
        _ = (α ^ 2 + α + 1) + (α + 1) := by ring
        _ = α + 1 := by rw [hαF, zero_add]
    have hα2p1 : α ^ 2 + 1 = α := by rw [hα2, add_assoc, hadd 1, add_zero]
    have hαpα2 : α + α ^ 2 = 1 := by rw [hα2, ← add_assoc, hadd α, zero_add]
    have hadd' : ∀ a b : F4, (match F4.add a b with
        | .z0 => (0 : F) | .o1 => 1 | .alp => α | .alp2 => α ^ 2) =
        (match a with | .z0 => (0 : F) | .o1 => 1 | .alp => α | .alp2 => α ^ 2) +
        (match b with | .z0 => (0 : F) | .o1 => 1 | .alp => α | .alp2 => α ^ 2) := by
      intro a b; cases a <;> cases b <;> dsimp [F4.add] <;>
        try first | exact (zero_add _).symm | exact (add_zero _).symm | exact (hadd _).symm
      · rw [add_comm]; exact hα2
      · rw [add_comm]; exact hα2p1.symm
      · exact hα2
      · exact hαpα2.symm
      · exact hα2p1.symm
      · rw [add_comm]; exact hαpα2.symm
    exact hadd' x y

private lemma exists_f4_proj {K F : Type*} [Field K] [Field F] (f : K →+* F) {x₀ : F}
    (hx₀ : x₀ ≠ 0) :
    ∃ φ : F →+ K, φ x₀ ≠ 0 ∧ ∀ r : K, ∀ y : F, φ (f r * y) = r * φ y := by
  let instAlg : Algebra K F := f.toAlgebra
  let b := @Module.Basis.ofVectorSpace K F _ _ instAlg.toModule
  have hrepr : b.repr x₀ ≠ 0 := fun h ↦ hx₀ (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨idx, hidx⟩ := Finsupp.ne_iff.mp hrepr
  refine ⟨⟨⟨fun y ↦ b.repr y idx, by simp⟩, fun y z ↦ by simp⟩, hidx, fun r y ↦ ?_⟩
  change b.repr (r • y) idx = r * b.repr y idx; simp

private lemma foldl_and_eq_true {n : ℕ} (q : Fin n → Bool) (init : Bool) :
    Fin.foldl n (fun acc i ↦ acc && q i) init = true ↔
      init = true ∧ ∀ i : Fin n, q i = true := by
  induction n generalizing init with
  | zero => simp
  | succ n ih => rw [Fin.foldl_succ, ih, Bool.and_eq_true, Fin.forall_fin_succ]; tauto

private lemma allN_eq_true_iff (n : ℕ) (p : ℕ → Bool) :
    allN n p = true ↔ ∀ k : ℕ, k < n → p k = true := by
  unfold allN; rw [foldl_and_eq_true]
  exact ⟨fun h k hk ↦ h.2 ⟨k, hk⟩, fun h ↦ ⟨rfl, fun i ↦ h i.1 i.2⟩⟩

private lemma allN_congr (n : ℕ) {p q : ℕ → Bool} (h : ∀ k < n, p k = q k) :
    allN n p = allN n q := by
  rw [Bool.eq_iff_iff, allN_eq_true_iff, allN_eq_true_iff]
  exact ⟨fun hp k hk ↦ h k hk ▸ hp k hk, fun hq k hk ↦ (h k hk).symm ▸ hq k hk⟩

private lemma fin_foldl_add {n : ℕ} (g : Fin n → ℕ) (init : ℕ) :
    Fin.foldl n (fun acc i ↦ acc + g i) init = init + ∑ i : Fin n, g i := by
  induction n generalizing init with
  | zero => simp
  | succ n ih => rw [Fin.foldl_succ, Fin.sum_univ_succ, ih (fun i ↦ g i.succ) (init + g 0)]; omega

private lemma f4_foldl_add {n : ℕ} (g : Fin n → F4) (init : F4) :
    Fin.foldl n (fun acc i ↦ acc + g i) init = init + ∑ i : Fin n, g i := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.sum_univ_succ, ih (fun i ↦ g i.succ) (init + g 0), add_assoc]

private lemma wt9F4_eq (u : Fin 9 → F4) :
    wt9F4 (fun k ↦ u (Fin.ofNat 9 k)) = hammingNorm u := by
  rw [wt9F4, hammingNorm_eq_card_filter, Finset.card_filter]
  have h1 : ∀ (acc : ℕ) (i : Fin 9),
      (if u (Fin.ofNat 9 i.1) == .z0 then acc else acc + 1) =
        acc + (if u i ≠ 0 then 1 else 0) := by
    intro acc i; have hi : Fin.ofNat 9 i.1 = i := Fin.ext (Nat.mod_eq_of_lt i.2); rw [hi]
    change (if u i == .z0 then acc else acc + 1) = acc + (if u i ≠ .z0 then 1 else 0)
    cases u i <;> simp
  simp_rw [h1]; rw [fin_foldl_add, zero_add]

private lemma cm9F4_eq (u v : Fin 9 → F4) (k : Fin 9) :
    cm9F4 (fun n ↦ u (Fin.ofNat 9 n)) (fun n ↦ v (Fin.ofNat 9 n)) k.1 = circMul u v k := by
  rw [cm9F4, f4_foldl_add]
  change (0 : F4) + _ = _
  rw [zero_add, circMul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : Fin.ofNat 9 i.1 = i := Fin.ext (Nat.mod_eq_of_lt i.2)
  have hsub : (k - i).1 = (9 + k.1 - i.1) % 9 := by rw [Fin.val_sub]; congr 1; omega
  have hki : Fin.ofNat 9 ((9 + k.1 - i.1) % 9) = k - i := by
    rw [← hsub]; exact Fin.ext (Nat.mod_eq_of_lt (k - i).2)
  rw [hi, hki]

private lemma wt9F4_congr {u₁ u₂ : ℕ → F4} (h : ∀ n < 9, u₁ n = u₂ n) :
    wt9F4 u₁ = wt9F4 u₂ := by
  unfold wt9F4; congr 1; ext acc i; rw [h i.1 i.2]

private lemma cm9F4_congr {u₁ u₂ v₁ v₂ : ℕ → F4}
    (hu : ∀ n < 9, u₁ n = u₂ n) (hv : ∀ n < 9, v₁ n = v₂ n) (k : ℕ) :
    cm9F4 u₁ v₁ k = cm9F4 u₂ v₂ k := by
  unfold cm9F4; congr 1; ext acc i
  rw [hu i.1 i.2, hv ((9 + k - i.1) % 9) (Nat.mod_lt _ (by decide))]

private lemma checkU2F4_congr {u₁ u₂ : ℕ → F4} (hu : ∀ n < 9, u₁ n = u₂ n) (d : ℕ) :
    checkU2F4 u₁ d = checkU2F4 u₂ d := by
  unfold checkU2F4; rw [wt9F4_congr hu]
  exact congrArg (fun b ↦ decide (1 + wt9F4 u₂ ≥ d) && b)
    (allN_congr 8 fun i _ ↦ allN_congr 3 fun c _ ↦
      congrArg (fun x ↦ decide (2 + x ≥ d))
        (wt9F4_congr fun n _ ↦ cm9F4_congr (fun _ _ ↦ rfl) hu n))

private lemma checkU3F4_congr {u₁ u₂ : ℕ → F4} (hu : ∀ n < 9, u₁ n = u₂ n) (d : ℕ) :
    checkU3F4 u₁ d = checkU3F4 u₂ d := by
  unfold checkU3F4
  refine allN_congr 8 fun i1 _ ↦ allN_congr 8 fun i2 _ ↦ ?_
  split_ifs
  · refine allN_congr 3 fun c1 _ ↦ allN_congr 3 fun c2 _ ↦ ?_
    rw [wt9F4_congr fun n _ ↦ cm9F4_congr (fun _ _ ↦ rfl) hu n]
  · rfl

private lemma f4_nz_exists {c : F4} (hc : c ≠ 0) : ∃ n : ℕ, n < 3 ∧ f4Nz n = c := by
  cases c
  · exact absurd rfl hc
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩

private lemma dc_q4_minDist_lb {F : Type*} [Field F] [DecidableEq F] (h2F : (2 : F) = 0)
    {α : F} (hαF : α ^ 2 + α + 1 = 0) (a4 b4 : Fin 9 → F4)
    (hab : ∀ k : ℕ, k < 9 →
      (cm9F4 (fun n ↦ a4 (Fin.ofNat 9 n)) (fun n ↦ b4 (Fin.ofNat 9 n)) k ==
        (if k == 0 then F4.o1 else F4.z0)) = true)
    (hu2 : checkU2F4 (fun n ↦ a4 (Fin.ofNat 9 n)) 7 = true)
    (hu3 : checkU3F4 (fun n ↦ a4 (Fin.ofNat 9 n)) 7 = true)
    (hv2 : checkU2F4 (fun n ↦ b4 (Fin.ofNat 9 n)) 7 = true)
    {c : Fin 9 × Fin 2 → F}
    (hc : c ∈ oneGenQCCode 9 ![1, TauCeti.codewordToPoly fun i ↦ f4ToF h2F hαF (a4 i)])
    (hc0 : c ≠ 0) : 7 ≤ hammingNorm c := by
  by_contra hlt
  have hle : hammingNorm c ≤ 6 := by omega
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hc0
  obtain ⟨φ, hφ0, hφ_mul⟩ := exists_f4_proj (f4ToF h2F hαF) hp₀
  let u : Fin 9 → F4 := fun i ↦ φ (c (i, 0))
  let v : Fin 9 → F4 := fun i ↦ φ (c (i, 1))
  have hcm := circMul_eq_of_mem_dc hc
  have hv_eq : v = circMul u a4 := by
    ext k; dsimp [v, u, circMul]; have hk := congrFun hcm k
    change c (k, 1) = ∑ i : Fin 9, c (i, 0) * f4ToF h2F hαF (a4 (k - i)) at hk
    rw [hk, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm (c (i, 0)), hφ_mul, mul_comm]
  have hwt_le : hammingNorm u + hammingNorm v ≤ 6 := by
    have hle_col : ∀ j : Fin 2,
        hammingNorm (fun i ↦ φ (c (i, j))) ≤ hammingNorm (fun i ↦ c (i, j)) := by
      intro j; simp only [hammingNorm_eq_card_filter]
      refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro h0; apply hi; simp [h0]
    rw [hammingNorm_prod_fin2] at hle
    exact le_trans (add_le_add (hle_col 0) (hle_col 1)) hle
  have huv0 : u ≠ 0 ∨ v ≠ 0 := by
    rcases p₀ with ⟨i, j⟩; fin_cases j
    · exact Or.inl fun h ↦ hφ0 (congrFun h i)
    · exact Or.inr fun h ↦ hφ0 (congrFun h i)
  have hab_fin : circMul a4 b4 = fun k : Fin 9 ↦ if k.1 = 0 then (1 : F4) else 0 := by
    ext k; have hk := hab k.1 k.2; rw [beq_iff_eq, cm9F4_eq] at hk
    by_cases h0 : k.1 = 0
    · simp only [h0, BEq.rfl, ↓reduceIte] at hk ⊢; exact hk
    · simp only [h0, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hk ⊢; exact hk
  have hu_from_v : u = circMul v b4 := by
    rw [hv_eq, circMul_assoc, hab_fin, circMul_comm, circMul_e0_left]
  have hu_nz : u ≠ 0 := by
    intro h0; rcases huv0 with h | hv0
    · exact h h0
    · apply hv0; rw [hv_eq, h0]; ext k; simp [circMul]
  have hv_nz : v ≠ 0 := by
    intro h0; apply hu_nz; rw [hu_from_v, h0]; ext k; simp [circMul]
  have check_bound : ∀ (p q a4' : Fin 9 → F4), p ≠ 0 → q = circMul p a4' →
      hammingNorm p + hammingNorm q ≤ 6 → hammingNorm p ≤ 3 →
      checkU2F4 (fun n ↦ a4' (Fin.ofNat 9 n)) 7 = true →
      (hammingNorm p ≤ 2 ∨ checkU3F4 (fun n ↦ a4' (Fin.ofNat 9 n)) 7 = true) → False := by
    intro p q a4' hp0 hq hsum hp3 hcU2 hcU3
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hp0
    let s : F4 := (p r)⁻¹
    let p' : Fin 9 → F4 := fun i ↦ s * p (i + r)
    let q' : Fin 9 → F4 := fun i ↦ s * q (i + r)
    have hs : s ≠ 0 := inv_ne_zero hr
    have hp'0 : p' 0 = 1 := by simp [p', s, inv_mul_cancel₀ hr]
    have hq' : q' = circMul p' a4' := circMul_rotScale r s hq
    have hwp : hammingNorm p' = hammingNorm p := hammingNorm_rotScale r hs p
    have hwq : hammingNorm q' = hammingNorm q := hammingNorm_rotScale r hs q
    have hsum' : hammingNorm p' + hammingNorm q' ≤ 6 := by omega
    rw [checkU2F4, Bool.and_eq_true, decide_eq_true_eq, allN_eq_true_iff] at hcU2
    rcases eq_u2_or_u3_of_hammingNorm_le_three hp'0 (by omega) with he0 | ⟨i, c, hi0, hc0, hu2f⟩ |
        ⟨i₁, i₂, c₁, c₂, h1, h2, hc1, hc2, hu3f⟩
    · have hp_fun : p' = fun k : Fin 9 ↦ if k.1 = 0 then (1 : F4) else 0 := funext he0
      have hq'_wt : hammingNorm q' = wt9F4 (fun n ↦ a4' (Fin.ofNat 9 n)) := by
        rw [hq', hp_fun, circMul_e0_left, wt9F4_eq]
      have h1_wt : hammingNorm p' = 1 := hammingNorm_u1 p' (by decide) he0
      have h7 : 1 + wt9F4 (fun n ↦ a4' (Fin.ofNat 9 n)) ≥ 7 := hcU2.1
      omega
    · obtain ⟨cn, hcn, rfl⟩ := f4_nz_exists hc0
      have hchk := (allN_eq_true_iff _ _).mp (hcU2.2 (i.1 - 1) (by omega)) cn hcn
      rw [decide_eq_true_eq, show i.1 - 1 + 1 = i.1 by omega] at hchk
      have hpn : ∀ n < 9, p' (Fin.ofNat 9 n) = u2F4n i.1 (f4Nz cn) n := fun n hn ↦ by
        rw [hu2f, u2F4n, show (Fin.ofNat 9 n).1 = n from Nat.mod_eq_of_lt hn]
        by_cases h0 : n = 0 <;> by_cases hi : n = i.1 <;> simp [h0, hi] <;> rfl
      have hq_wt :
          hammingNorm q' = wt9F4 (cm9F4 (u2F4n i.1 (f4Nz cn)) fun n ↦ a4' (Fin.ofNat 9 n)) := by
        rw [← wt9F4_eq q']
        exact wt9F4_congr fun n hn ↦ by
          have hn' : Fin.ofNat 9 n = ⟨n, hn⟩ := Fin.ext (Nat.mod_eq_of_lt hn)
          rw [hn', hq', ← cm9F4_eq p' a4' ⟨n, hn⟩]
          exact cm9F4_congr hpn (fun _ _ ↦ rfl) n
      have hp_wt : hammingNorm p' = 2 := hammingNorm_u2 p' hi0 hc0 hu2f
      omega
    · have hp_wt : hammingNorm p' = 3 := hammingNorm_u3 p' h1 h2 hc1 hc2 hu3f
      rcases hcU3 with hp2 | hcU3; · omega
      obtain ⟨cn₁, hcn1, rfl⟩ := f4_nz_exists hc1
      obtain ⟨cn₂, hcn2, rfl⟩ := f4_nz_exists hc2
      unfold checkU3F4 at hcU3; rw [allN_eq_true_iff] at hcU3
      have hcU3' := hcU3 (i₁.1 - 1) (by omega)
      rw [allN_eq_true_iff] at hcU3'
      have hcU3'' := hcU3' (i₂.1 - 1) (by omega)
      split_ifs at hcU3'' with hlt_idx
      swap; · omega
      rw [allN_eq_true_iff] at hcU3''
      have hchk := (allN_eq_true_iff _ _).mp (hcU3'' cn₁ hcn1) cn₂ hcn2
      rw [decide_eq_true_eq, show i₁.1 - 1 + 1 = i₁.1 by omega,
        show i₂.1 - 1 + 1 = i₂.1 by omega] at hchk
      have hpn : ∀ n < 9, p' (Fin.ofNat 9 n) = u3F4n i₁.1 i₂.1 (f4Nz cn₁) (f4Nz cn₂) n :=
        fun n hn ↦ by
          rw [hu3f, u3F4n, show (Fin.ofNat 9 n).1 = n from Nat.mod_eq_of_lt hn]
          by_cases h0 : n = 0 <;> by_cases h1n : n = i₁.1 <;> by_cases h2n : n = i₂.1 <;>
            simp [h0, h1n, h2n] <;> rfl
      have hq_wt : hammingNorm q' =
          wt9F4 (cm9F4 (u3F4n i₁.1 i₂.1 (f4Nz cn₁) (f4Nz cn₂)) fun n ↦ a4' (Fin.ofNat 9 n)) := by
        rw [← wt9F4_eq q']
        exact wt9F4_congr fun n hn ↦ by
          have hn' : Fin.ofNat 9 n = ⟨n, hn⟩ := Fin.ext (Nat.mod_eq_of_lt hn)
          rw [hn', hq', ← cm9F4_eq p' a4' ⟨n, hn⟩]
          exact cm9F4_congr hpn (fun _ _ ↦ rfl) n
      omega
  by_cases hu3_le : hammingNorm u ≤ 3
  · exact check_bound u v a4 hu_nz hv_eq hwt_le hu3_le hu2 (Or.inr hu3)
  · exact check_bound v u b4 hv_nz hu_from_v (by omega) (by omega) hv2 (Or.inl (by omega))

private lemma dc_q4_minDist_eq {F : Type*} [Field F] [DecidableEq F] (h2F : (2 : F) = 0)
    {α : F} (hαF : α ^ 2 + α + 1 = 0) (a4 b4 u4 : Fin 9 → F4)
    (hab : ∀ k : ℕ, k < 9 →
      (cm9F4 (fun n ↦ a4 (Fin.ofNat 9 n)) (fun n ↦ b4 (Fin.ofNat 9 n)) k ==
        (if k == 0 then F4.o1 else F4.z0)) = true)
    (hu2 : checkU2F4 (fun n ↦ a4 (Fin.ofNat 9 n)) 7 = true)
    (hu3 : checkU3F4 (fun n ↦ a4 (Fin.ofNat 9 n)) 7 = true)
    (hv2 : checkU2F4 (fun n ↦ b4 (Fin.ofNat 9 n)) 7 = true)
    (hu_nz : u4 ≠ 0) (hw : hammingNorm u4 + hammingNorm (circMul u4 a4) = 7) :
    (oneGenQCCode 9 ![1, TauCeti.codewordToPoly fun i ↦ f4ToF h2F hαF (a4 i)] :
      Set (Fin 9 × Fin 2 → F)).hammingMinDist = 7 := by
  let aVec : Fin 9 → F := fun i ↦ f4ToF h2F hαF (a4 i)
  let c₀ : Fin 9 × Fin 2 → F
    | (i, 0) => f4ToF h2F hαF (u4 i)
    | (i, 1) => f4ToF h2F hαF (circMul u4 a4 i)
  have hc₀_mem : c₀ ∈ oneGenQCCode 9 ![1, TauCeti.codewordToPoly aVec] := by
    apply mem_dc_of_eq_circMul; ext k; simp only [c₀, circMul, map_sum, map_mul]; rfl
  have hc₀_nz : c₀ ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu_nz
    intro h; apply hi; exact (map_eq_zero (f4ToF h2F hαF)).mp (congrFun h (i, 0))
  have hc₀_wt : hammingNorm c₀ = 7 := by
    have hinj : ∀ w : Fin 9 → F4, hammingNorm (fun i ↦ f4ToF h2F hαF (w i)) = hammingNorm w := by
      intro w; simp only [hammingNorm_eq_card_filter]; congr 1; ext i; simp [map_eq_zero]
    rw [hammingNorm_prod_fin2]
    change hammingNorm (fun i ↦ f4ToF h2F hαF (u4 i)) +
      hammingNorm (fun i ↦ f4ToF h2F hαF (circMul u4 a4 i)) = 7
    rw [hinj u4, hinj (circMul u4 a4), hw]
  have hne_bot : (oneGenQCCode 9 ![1, TauCeti.codewordToPoly aVec]).toAddSubgroup ≠ ⊥ := by
    intro h; apply hc₀_nz
    have : c₀ ∈ (⊥ : AddSubgroup (Fin 9 × Fin 2 → F)) := h ▸ hc₀_mem
    exact this
  have hle : (oneGenQCCode 9 ![1, TauCeti.codewordToPoly aVec] :
      Set (Fin 9 × Fin 2 → F)).hammingMinDist ≤ 7 :=
    (Set.hammingMinDist_le_hammingNorm (zero_mem _) hc₀_mem hc₀_nz).trans_eq hc₀_wt
  have hge : 7 ≤ (oneGenQCCode 9 ![1, TauCeti.codewordToPoly aVec] :
      Set (Fin 9 × Fin 2 → F)).hammingMinDist :=
    (Set.le_hammingMinDist_iff_hammingNorm hne_bot).mpr fun c hc hc0 ↦
      dc_q4_minDist_lb h2F hαF a4 b4 hab hu2 hu3 hv2 hc hc0
  exact le_antisymm hle hge

/-- Minimum distance `7` for the first `[18, 9, 7]_4` code of Example 3.8. -/
theorem example3_8_q4_a1_minDist {F : Type*} [Field F] [DecidableEq F] (h2F : (2 : F) = 0)
    {α : F} (hαF : α ^ 2 + α + 1 = 0) :
    let a₁ : F[X] := C (α ^ 2) * X ^ 8 + C (α ^ 2) * X ^ 7 + C (α ^ 2) * X ^ 6 + X ^ 3 + X + 1
    (oneGenQCCode 9 ![1, a₁] : Set (Fin 9 × Fin 2 → F)).hammingMinDist = 7 := by
  intro a₁
  let a4 : Fin 9 → F4 := fun i ↦ a1_4n i.1
  let b4 : Fin 9 → F4 := fun i ↦ b1_4n i.1
  let u4 : Fin 9 → F4 := fun i ↦ if i.1 = 0 then .o1 else .z0
  have ha1_eq : TauCeti.codewordToPoly (fun i : Fin 9 ↦ f4ToF h2F hαF (a4 i)) = a₁ := by
    change (∑ i : Fin 9, monomial i.1 (f4ToF h2F hαF (a1_4n i.1))) = a₁
    rw [sum_fin9 fun k ↦ monomial k (f4ToF h2F hαF (a1_4n k))]
    dsimp only [a1_4n]
    simp only [← C_mul_X_pow_eq_monomial]
    have hz : (f4ToF h2F hαF) .z0 = 0 := rfl
    have ho : (f4ToF h2F hαF) .o1 = 1 := rfl
    have ha2 : (f4ToF h2F hαF) .alp2 = α ^ 2 := rfl
    rw [hz, ho, ha2]
    dsimp [a₁]; simp only [map_zero, map_one]; ring
  rw [← ha1_eq]
  have hd := ex38_q4_decide
  have ha_congr : ∀ n < 9, a4 (Fin.ofNat 9 n) = a1_4n n := fun n hn ↦
    by simp [a4, Fin.ofNat, Nat.mod_eq_of_lt hn]
  have hb_congr : ∀ n < 9, b4 (Fin.ofNat 9 n) = b1_4n n := fun n hn ↦
    by simp [b4, Fin.ofNat, Nat.mod_eq_of_lt hn]
  refine dc_q4_minDist_eq h2F hαF a4 b4 u4 ?_ ?_ ?_ ?_ (fun h ↦ by cases congrFun h 0) ?_
  · intro k hk
    rw [cm9F4_congr ha_congr hb_congr]
    exact (allN_eq_true_iff _ _).mp hd.1 k hk
  · rw [checkU2F4_congr ha_congr]; exact hd.2.2.2.2.1
  · rw [checkU3F4_congr ha_congr]; exact hd.2.2.2.2.2.1
  · rw [checkU2F4_congr hb_congr]; exact hd.2.2.2.2.2.2.1
  · have hw1 : hammingNorm u4 = 1 := hammingNorm_u1 u4 (by decide) fun _ ↦ rfl
    have hw2 : hammingNorm (circMul u4 a4) = 6 := by
      have heq : circMul u4 a4 = a4 := circMul_e0_left a4
      rw [heq, ← wt9F4_eq a4, wt9F4_congr ha_congr]
      exact hd.2.2.1
    omega

/-- Minimum distance `7` for the second `[18, 9, 7]_4` code of Example 3.8. -/
theorem example3_8_q4_a2_minDist {F : Type*} [Field F] [DecidableEq F] (h2F : (2 : F) = 0)
    {α : F} (hαF : α ^ 2 + α + 1 = 0) :
    let a₂ : F[X] := X ^ 7 + X ^ 6 + X ^ 5 + C α * X ^ 4 + C (α ^ 2) * X ^ 3 +
      C (α ^ 2) * X ^ 2 + C α * X + C (α ^ 2)
    (oneGenQCCode 9 ![1, a₂] : Set (Fin 9 × Fin 2 → F)).hammingMinDist = 7 := by
  intro a₂
  let a4 : Fin 9 → F4 := fun i ↦ a2_4n i.1
  let b4 : Fin 9 → F4 := fun i ↦ b2_4n i.1
  let u4 : Fin 9 → F4 := fun i ↦ u2_4n i.1
  have ha2_eq : TauCeti.codewordToPoly (fun i : Fin 9 ↦ f4ToF h2F hαF (a4 i)) = a₂ := by
    change (∑ i : Fin 9, monomial i.1 (f4ToF h2F hαF (a2_4n i.1))) = a₂
    rw [sum_fin9 fun k ↦ monomial k (f4ToF h2F hαF (a2_4n k))]
    dsimp only [a2_4n]
    simp only [← C_mul_X_pow_eq_monomial]
    have hz : (f4ToF h2F hαF) .z0 = 0 := rfl
    have ho : (f4ToF h2F hαF) .o1 = 1 := rfl
    have ha : (f4ToF h2F hαF) .alp = α := rfl
    have ha2 : (f4ToF h2F hαF) .alp2 = α ^ 2 := rfl
    rw [hz, ho, ha, ha2]
    dsimp [a₂]; simp only [map_zero, map_one]; ring
  rw [← ha2_eq]
  have hd := ex38_q4_decide
  have ha_congr : ∀ n < 9, a4 (Fin.ofNat 9 n) = a2_4n n := fun n hn ↦
    by simp [a4, Fin.ofNat, Nat.mod_eq_of_lt hn]
  have hb_congr : ∀ n < 9, b4 (Fin.ofNat 9 n) = b2_4n n := fun n hn ↦
    by simp [b4, Fin.ofNat, Nat.mod_eq_of_lt hn]
  have hu_congr : ∀ n < 9, u4 (Fin.ofNat 9 n) = u2_4n n := fun n hn ↦
    by simp [u4, Fin.ofNat, Nat.mod_eq_of_lt hn]
  refine dc_q4_minDist_eq h2F hαF a4 b4 u4 ?_ ?_ ?_ ?_ (fun h ↦ by cases congrFun h 0) ?_
  · intro k hk
    rw [cm9F4_congr ha_congr hb_congr]
    exact (allN_eq_true_iff _ _).mp hd.2.1 k hk
  · rw [checkU2F4_congr ha_congr]; exact hd.2.2.2.2.2.2.2.1
  · rw [checkU3F4_congr ha_congr]; exact hd.2.2.2.2.2.2.2.2.1
  · rw [checkU2F4_congr hb_congr]; exact hd.2.2.2.2.2.2.2.2.2
  · rw [← wt9F4_eq u4, ← wt9F4_eq (circMul u4 a4), wt9F4_congr hu_congr,
      wt9F4_congr (u₁ := fun n ↦ circMul u4 a4 (Fin.ofNat 9 n)) (u₂ := cm9F4 u2_4n a2_4n)
        fun n hn ↦ by
          have hn' : Fin.ofNat 9 n = ⟨n, hn⟩ := Fin.ext (Nat.mod_eq_of_lt hn)
          rw [hn', ← cm9F4_eq u4 a4 ⟨n, hn⟩]
          exact cm9F4_congr hu_congr ha_congr n]
    exact hd.2.2.2.1

local instance instFactPrimeFiveEx38 : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma wt8Z5_eq (u : Fin 8 → ZMod 5) :
    wt8Z5 (fun k ↦ (u (Fin.ofNat 8 k)).val) = hammingNorm u := by
  rw [wt8Z5, hammingNorm_eq_card_filter, Finset.card_filter]
  have h1 : ∀ (acc : ℕ) (i : Fin 8),
      (if (u (Fin.ofNat 8 i.1)).val % 5 == 0 then acc else acc + 1) =
        acc + (if u i ≠ 0 then 1 else 0) := by
    intro acc i; have hi : Fin.ofNat 8 i.1 = i := Fin.ext (Nat.mod_eq_of_lt i.2); rw [hi]
    have hlt : (u i).val < 5 := ZMod.val_lt (u i)
    have hz : (u i).val = 0 ↔ u i = 0 :=
      ⟨fun h ↦ by simpa [h] using (ZMod.natCast_zmod_val (u i)).symm, fun h ↦ by simp [h]⟩
    by_cases h : u i = 0
    · simp [h]
    · have hnz : (u i).val % 5 ≠ 0 := by rw [Nat.mod_eq_of_lt hlt]; exact fun e ↦ h (hz.mp e)
      simp [h, beq_false_of_ne hnz]
  simp_rw [h1]; rw [fin_foldl_add, zero_add]

private lemma cm8Z5_eq (u v : Fin 8 → ZMod 5) (k : Fin 8) :
    cm8Z5 (fun n ↦ (u (Fin.ofNat 8 n)).val) (fun n ↦ (v (Fin.ofNat 8 n)).val) k.1 =
      (circMul u v k).val := by
  rw [cm8Z5]
  have hmul_sum :
      Fin.foldl 8 (fun acc i ↦
          acc + (u (Fin.ofNat 8 i.1)).val * (v (Fin.ofNat 8 ((8 + k.1 - i.1) % 8))).val) 0 =
        ∑ i : Fin 8, (u i).val * (v (k - i)).val := by
    rw [fin_foldl_add, zero_add]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : Fin.ofNat 8 i.1 = i := Fin.ext (Nat.mod_eq_of_lt i.2)
    have hsub : (k - i).1 = (8 + k.1 - i.1) % 8 := by rw [Fin.val_sub]; congr 1; omega
    have hki : Fin.ofNat 8 ((8 + k.1 - i.1) % 8) = k - i := by
      rw [← hsub]; exact Fin.ext (Nat.mod_eq_of_lt (k - i).2)
    rw [hi, hki]
  rw [hmul_sum, circMul]
  have hcast : ((∑ i : Fin 8, (u i).val * (v (k - i)).val : ℕ) : ZMod 5) =
      ∑ i : Fin 8, u i * v (k - i) := by
    simp [Nat.cast_sum, Nat.cast_mul]
  rw [← ZMod.val_natCast, hcast]

private lemma wt8Z5_congr {u₁ u₂ : ℕ → ℕ} (h : ∀ n < 8, u₁ n % 5 = u₂ n % 5) :
    wt8Z5 u₁ = wt8Z5 u₂ := by
  unfold wt8Z5; congr 1; ext acc i; rw [h i.1 i.2]

private lemma cm8Z5_congr {u₁ u₂ v₁ v₂ : ℕ → ℕ}
    (hu : ∀ n < 8, u₁ n % 5 = u₂ n % 5) (hv : ∀ n < 8, v₁ n % 5 = v₂ n % 5) (k : ℕ) :
    cm8Z5 u₁ v₁ k = cm8Z5 u₂ v₂ k := by
  unfold cm8Z5; simp_rw [fin_foldl_add, zero_add]
  have hcast : ∀ u v : ℕ → ℕ,
      (∑ i : Fin 8, u i.1 * v ((8 + k - i.1) % 8)) % 5 =
        (∑ i : Fin 8, ((u i.1 : ZMod 5) * (v ((8 + k - i.1) % 8) : ZMod 5))).val := by
    intro u v; rw [← ZMod.val_natCast]; push_cast; rfl
  rw [hcast u₁ v₁, hcast u₂ v₂]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (u₁ i.1 : ZMod 5) = u₂ i.1 := by
    rw [← ZMod.natCast_mod, hu i.1 i.2, ZMod.natCast_mod]
  have h2 : (v₁ ((8 + k - i.1) % 8) : ZMod 5) = v₂ ((8 + k - i.1) % 8) := by
    rw [← ZMod.natCast_mod, hv _ (Nat.mod_lt _ (by decide)), ZMod.natCast_mod]
  rw [h1, h2]

private lemma checkU2Z5_congr {u₁ u₂ : ℕ → ℕ} (hu : ∀ n < 8, u₁ n % 5 = u₂ n % 5) (d : ℕ) :
    checkU2Z5 u₁ d = checkU2Z5 u₂ d := by
  unfold checkU2Z5; rw [wt8Z5_congr hu]
  exact congrArg (fun b ↦ decide (1 + wt8Z5 u₂ ≥ d) && b)
    (allN_congr 7 fun i _ ↦ allN_congr 4 fun c _ ↦
      congrArg (fun x ↦ decide (2 + x ≥ d))
        (wt8Z5_congr fun n _ ↦ by rw [cm8Z5_congr (fun _ _ ↦ rfl) hu n]))

private lemma checkU3Z5_congr {u₁ u₂ : ℕ → ℕ} (hu : ∀ n < 8, u₁ n % 5 = u₂ n % 5) (d : ℕ) :
    checkU3Z5 u₁ d = checkU3Z5 u₂ d := by
  unfold checkU3Z5
  refine allN_congr 7 fun i1 _ ↦ allN_congr 7 fun i2 _ ↦ ?_
  split_ifs
  · refine allN_congr 4 fun c1 _ ↦ allN_congr 4 fun c2 _ ↦ ?_
    rw [wt8Z5_congr fun n _ ↦ by rw [cm8Z5_congr (fun _ _ ↦ rfl) hu n]]
  · rfl

private lemma z5_nz_exists {c : ZMod 5} (hc : c ≠ 0) :
    ∃ n : ℕ, n < 4 ∧ ((n + 1 : ℕ) : ZMod 5) = c := by
  have h0 : c.val ≠ 0 := fun e ↦ hc (by simpa [e] using (ZMod.natCast_zmod_val c).symm)
  have h5 := ZMod.val_lt c
  exact ⟨c.val - 1, by omega, by rw [show c.val - 1 + 1 = c.val by omega, ZMod.natCast_zmod_val]⟩

private lemma k1_5n_lt : ∀ n : ℕ, k1_5n n < 5
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => by decide
  | n + 8 => by simp [k1_5n]

private lemma dc_q5_u_le3_false (a5 : Fin 8 → ZMod 5) (d : ℕ) {p q : Fin 8 → ZMod 5}
    (hp0 : p ≠ 0) (hq : q = circMul p a5) (hsum : hammingNorm p + hammingNorm q ≤ d - 1)
    (hp3 : hammingNorm p ≤ 3) (hu2 : checkU2Z5 (fun n ↦ (a5 (Fin.ofNat 8 n)).val) d = true)
    (hu3 : hammingNorm p ≤ 2 ∨ checkU3Z5 (fun n ↦ (a5 (Fin.ofNat 8 n)).val) d = true) :
    False := by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hp0
  let s : ZMod 5 := (p r)⁻¹
  let p' : Fin 8 → ZMod 5 := fun i ↦ s * p (i + r)
  let q' : Fin 8 → ZMod 5 := fun i ↦ s * q (i + r)
  have hs : s ≠ 0 := inv_ne_zero hr
  have hp'0 : p' 0 = 1 := by simp [p', s, inv_mul_cancel₀ hr]
  have hq' : q' = circMul p' a5 := circMul_rotScale r s hq
  have hwp : hammingNorm p' = hammingNorm p := hammingNorm_rotScale r hs p
  have hwq : hammingNorm q' = hammingNorm q := hammingNorm_rotScale r hs q
  rw [checkU2Z5, Bool.and_eq_true, decide_eq_true_eq, allN_eq_true_iff] at hu2
  rcases eq_u2_or_u3_of_hammingNorm_le_three hp'0 (by omega) with he0 | ⟨i, c, hi0, hc0, hu2f⟩ |
      ⟨i₁, i₂, c₁, c₂, h1, h2, hc1, hc2, hu3f⟩
  · have hp_fun : p' = fun k : Fin 8 ↦ if k.1 = 0 then (1 : ZMod 5) else 0 := funext he0
    have hq'_wt : hammingNorm q' = wt8Z5 (fun n ↦ (a5 (Fin.ofNat 8 n)).val) := by
      rw [hq', hp_fun, circMul_e0_left, wt8Z5_eq]
    have h1_wt : hammingNorm p' = 1 := hammingNorm_u1 p' (by decide) he0
    have hd1 : 1 + wt8Z5 (fun n ↦ (a5 (Fin.ofNat 8 n)).val) ≥ d := hu2.1
    omega
  · obtain ⟨cn, hcn, rfl⟩ := z5_nz_exists hc0
    have hi0' : i.1 ≠ 0 := Fin.val_ne_of_ne hi0
    have hchk := (allN_eq_true_iff _ _).mp (hu2.2 (i.1 - 1) (by omega)) cn hcn
    rw [decide_eq_true_eq, show i.1 - 1 + 1 = i.1 by omega] at hchk
    have hpn : ∀ n < 8, (p' (Fin.ofNat 8 n)).val % 5 = u2Z5n i.1 (cn + 1) n % 5 := fun n hn ↦ by
      rw [hu2f, u2Z5n, show (Fin.ofNat 8 n).1 = n from Nat.mod_eq_of_lt hn]
      by_cases h0 : n = 0 <;> by_cases hi : n = i.1
      · exfalso; omega
      · simp [h0, ZMod.val_one]
      · have h_lhs : (if i.1 = 0 then (1 : ZMod 5) else
            if i.1 = i.1 then ((cn + 1 : ℕ) : ZMod 5) else 0) =
            ((cn + 1 : ℕ) : ZMod 5) := by simp [hi0']
        rw [hi, h_lhs, ZMod.val_natCast_of_lt (by omega : cn + 1 < 5)]; simp [hi0']
      · simp [h0, hi]
    have hq_wt : hammingNorm q' =
        wt8Z5 (cm8Z5 (u2Z5n i.1 (cn + 1)) fun n ↦ (a5 (Fin.ofNat 8 n)).val) := by
      rw [← wt8Z5_eq q']
      exact wt8Z5_congr fun n hn ↦ by
        have hn' : Fin.ofNat 8 n = ⟨n, hn⟩ := Fin.ext (Nat.mod_eq_of_lt hn)
        rw [hn', hq', ← cm8Z5_eq p' a5 ⟨n, hn⟩, cm8Z5_congr hpn (fun _ _ ↦ rfl) n]
    have hp_wt : hammingNorm p' = 2 := hammingNorm_u2 p' hi0 hc0 hu2f
    omega
  · have hp_wt : hammingNorm p' = 3 := hammingNorm_u3 p' h1 h2 hc1 hc2 hu3f
    rcases hu3 with hp2 | hcU3; · omega
    obtain ⟨cn₁, hcn1, rfl⟩ := z5_nz_exists hc1
    obtain ⟨cn₂, hcn2, rfl⟩ := z5_nz_exists hc2
    unfold checkU3Z5 at hcU3; rw [allN_eq_true_iff] at hcU3
    have hcU3' := hcU3 (i₁.1 - 1) (by omega)
    rw [allN_eq_true_iff] at hcU3'
    have hcU3'' := hcU3' (i₂.1 - 1) (by omega)
    split_ifs at hcU3'' with hlt_idx
    swap; · omega
    rw [allN_eq_true_iff] at hcU3''
    have hchk := (allN_eq_true_iff _ _).mp (hcU3'' cn₁ hcn1) cn₂ hcn2
    rw [decide_eq_true_eq, show i₁.1 - 1 + 1 = i₁.1 by omega,
      show i₂.1 - 1 + 1 = i₂.1 by omega] at hchk
    have hpn : ∀ n < 8, (p' (Fin.ofNat 8 n)).val % 5 =
        u3Z5n i₁.1 i₂.1 (cn₁ + 1) (cn₂ + 1) n % 5 := fun n hn ↦ by
      rw [hu3f, u3Z5n, show (Fin.ofNat 8 n).1 = n from Nat.mod_eq_of_lt hn]
      have hi1_0 : i₁.1 ≠ 0 := by omega
      have hi2_0 : i₂.1 ≠ 0 := by omega
      have h12 : i₂.1 ≠ i₁.1 := by omega
      by_cases h0 : n = 0 <;> by_cases h1n : n = i₁.1 <;> by_cases h2n : n = i₂.1
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · simp [h0, ZMod.val_one]
      · exfalso; omega
      · have h_lhs :
            (if i₁.1 = 0 then (1 : ZMod 5) else
              if i₁.1 = i₁.1 then ((cn₁ + 1 : ℕ) : ZMod 5) else
                if i₁.1 = i₂.1 then ((cn₂ + 1 : ℕ) : ZMod 5) else 0) =
              ((cn₁ + 1 : ℕ) : ZMod 5) := by simp [hi1_0]
        rw [h1n, h_lhs, ZMod.val_natCast_of_lt (by omega : cn₁ + 1 < 5)]; simp [hi1_0]
      · have h_lhs :
            (if i₂.1 = 0 then (1 : ZMod 5) else
              if i₂.1 = i₁.1 then ((cn₁ + 1 : ℕ) : ZMod 5) else
                if i₂.1 = i₂.1 then ((cn₂ + 1 : ℕ) : ZMod 5) else 0) =
              ((cn₂ + 1 : ℕ) : ZMod 5) := by simp [hi2_0, h12]
        rw [h2n, h_lhs, ZMod.val_natCast_of_lt (by omega : cn₂ + 1 < 5)]; simp [hi2_0, h12]
      · simp [h0, h1n, h2n]
    have hq_wt : hammingNorm q' =
        wt8Z5 (cm8Z5 (u3Z5n i₁.1 i₂.1 (cn₁ + 1) (cn₂ + 1)) fun n ↦ (a5 (Fin.ofNat 8 n)).val) := by
      rw [← wt8Z5_eq q']
      exact wt8Z5_congr fun n hn ↦ by
        have hn' : Fin.ofNat 8 n = ⟨n, hn⟩ := Fin.ext (Nat.mod_eq_of_lt hn)
        rw [hn', hq', ← cm8Z5_eq p' a5 ⟨n, hn⟩, cm8Z5_congr hpn (fun _ _ ↦ rfl) n]
    omega

/-- Minimum distance `6` for the second `[16, 8, 6]_5` code of Example 3.8. -/
theorem example3_8_q5_a2_minDist :
    let a₂ : (ZMod 5)[X] := 4 * X ^ 7 + 4 * X ^ 6 + 4 * X ^ 5 + 2 * X ^ 3 + 4
    (oneGenQCCode 8 ![1, a₂] : Set (Fin 8 × Fin 2 → ZMod 5)).hammingMinDist = 6 := by
  intro a₂
  let a5 : Fin 8 → ZMod 5 := fun i ↦ (a2_5n i.1 : ZMod 5)
  let b5 : Fin 8 → ZMod 5 := fun i ↦ (b2_5n i.1 : ZMod 5)
  have ha2_eq : TauCeti.codewordToPoly a5 = a₂ := by
    change (∑ i : Fin 8, monomial i.1 (a2_5n i.1 : ZMod 5)) = a₂
    rw [sum_fin8 fun k ↦ monomial k (a2_5n k : ZMod 5)]
    dsimp only [a2_5n]
    simp only [← C_mul_X_pow_eq_monomial, map_natCast]
    dsimp [a₂]; ring
  rw [← ha2_eq]
  have hd := ex38_q5_decide
  have ha_congr : ∀ n < 8, (a5 (Fin.ofNat 8 n)).val % 5 = a2_5n n % 5 := fun n hn ↦ by
    simp [a5, Fin.ofNat, Nat.mod_eq_of_lt hn, ZMod.val_natCast]
  have hb_congr : ∀ n < 8, (b5 (Fin.ofNat 8 n)).val % 5 = b2_5n n % 5 := fun n hn ↦ by
    simp [b5, Fin.ofNat, Nat.mod_eq_of_lt hn, ZMod.val_natCast]
  let c₀ : Fin 8 × Fin 2 → ZMod 5
    | (i, 0) => if i.1 = 0 then 1 else 0
    | (i, 1) => a5 i
  have hc₀_mem : c₀ ∈ oneGenQCCode 8 ![1, TauCeti.codewordToPoly a5] := by
    apply mem_dc_of_eq_circMul; exact (circMul_e0_left a5).symm
  have hc₀_nz : c₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h (0, 0); dsimp [c₀] at h0; revert h0; decide
  have hc₀_wt : hammingNorm c₀ = 6 := by
    rw [hammingNorm_prod_fin2]
    have h0 : hammingNorm (fun i : Fin 8 ↦ c₀ (i, 0)) = 1 :=
      hammingNorm_u1 (fun i ↦ c₀ (i, 0)) (by decide) fun _ ↦ rfl
    have h1 : hammingNorm (fun i : Fin 8 ↦ c₀ (i, 1)) = 5 := by
      change hammingNorm a5 = 5
      rw [← wt8Z5_eq a5, wt8Z5_congr ha_congr]
      exact hd.2.1
    omega
  have hne_bot : (oneGenQCCode 8 ![1, TauCeti.codewordToPoly a5]).toAddSubgroup ≠ ⊥ := by
    intro h; apply hc₀_nz
    have : c₀ ∈ (⊥ : AddSubgroup (Fin 8 × Fin 2 → ZMod 5)) := h ▸ hc₀_mem
    exact this
  have hle : (oneGenQCCode 8 ![1, TauCeti.codewordToPoly a5] :
      Set (Fin 8 × Fin 2 → ZMod 5)).hammingMinDist ≤ 6 :=
    (Set.hammingMinDist_le_hammingNorm (zero_mem _) hc₀_mem hc₀_nz).trans_eq hc₀_wt
  have hge : 6 ≤ (oneGenQCCode 8 ![1, TauCeti.codewordToPoly a5] :
      Set (Fin 8 × Fin 2 → ZMod 5)).hammingMinDist := by
    refine (Set.le_hammingMinDist_iff_hammingNorm hne_bot).mpr fun c hc hc0 ↦ ?_
    by_contra hlt
    have hle5 : hammingNorm c ≤ 5 := by omega
    rw [hammingNorm_prod_fin2] at hle5
    let u : Fin 8 → ZMod 5 := fun i ↦ c (i, 0)
    let v : Fin 8 → ZMod 5 := fun i ↦ c (i, 1)
    change hammingNorm u + hammingNorm v ≤ 5 at hle5
    have hv : v = circMul u a5 := circMul_eq_of_mem_dc hc
    have hab : circMul a5 b5 = fun k : Fin 8 ↦ if k.1 = 0 then (1 : ZMod 5) else 0 := by
      ext k; apply ZMod.val_injective
      have hk := (allN_eq_true_iff _ _).mp hd.2.2.2.2.2.2.1 k.1 k.2
      rw [beq_iff_eq, ← cm8Z5_congr ha_congr hb_congr k.1, cm8Z5_eq a5 b5 k] at hk
      rw [hk]; by_cases h0 : k.1 = 0
      · simp [h0, ZMod.val_one]
      · simp [h0]
    have hu : u = circMul v b5 := by rw [hv, circMul_assoc, hab, circMul_comm, circMul_e0_left]
    have hu_nz : u ≠ 0 := fun h0 ↦ hc0 (by
      have hv0 : v = 0 := by rw [hv, h0]; ext k; simp [circMul]
      ext ⟨i, j⟩; fin_cases j
      · exact congrFun h0 i
      · exact congrFun hv0 i)
    have hv_nz : v ≠ 0 := fun h0 ↦ hu_nz (by rw [hu, h0]; ext k; simp [circMul])
    have ha5_chk : checkU2Z5 (fun n ↦ (a5 (Fin.ofNat 8 n)).val) 6 = true := by
      rw [checkU2Z5_congr ha_congr]; exact hd.2.2.2.2.2.2.2.2.2.2.1
    have hb5_chk : checkU2Z5 (fun n ↦ (b5 (Fin.ofNat 8 n)).val) 6 = true := by
      rw [checkU2Z5_congr hb_congr]; exact hd.2.2.2.2.2.2.2.2.2.2.2
    by_cases hu2 : hammingNorm u ≤ 2
    · exact dc_q5_u_le3_false a5 6 hu_nz hv hle5 (by omega) ha5_chk (Or.inl hu2)
    · exact dc_q5_u_le3_false b5 6 hv_nz hu (by omega) (by omega) hb5_chk (Or.inl (by omega))
  exact le_antisymm hle hge

/-- Minimum distance `7` for the first `[16, 8, 7]_5` code of Example 3.8. -/
theorem example3_8_q5_a1_minDist :
    let a₁ : (ZMod 5)[X] := 4 * X ^ 7 + 4 * X ^ 6 + X ^ 3 + 4 * X ^ 2 + 3 * X + 2
    (oneGenQCCode 8 ![1, a₁] : Set (Fin 8 × Fin 2 → ZMod 5)).hammingMinDist = 7 := by
  intro a₁
  let a5 : Fin 8 → ZMod 5 := fun i ↦ (a1_5n i.1 : ZMod 5)
  let b5 : Fin 8 → ZMod 5 := fun i ↦ (b1_5n i.1 : ZMod 5)
  let k5 : Fin 8 → ZMod 5 := fun i ↦ (k1_5n i.1 : ZMod 5)
  have ha1_eq : TauCeti.codewordToPoly a5 = a₁ := by
    change (∑ i : Fin 8, monomial i.1 (a1_5n i.1 : ZMod 5)) = a₁
    rw [sum_fin8 fun k ↦ monomial k (a1_5n k : ZMod 5)]
    dsimp only [a1_5n]
    simp only [← C_mul_X_pow_eq_monomial, map_natCast]
    dsimp [a₁]; ring
  rw [← ha1_eq]
  have hd := ex38_q5_decide
  have ha_congr : ∀ n < 8, (a5 (Fin.ofNat 8 n)).val % 5 = a1_5n n % 5 := fun n hn ↦ by
    simp [a5, Fin.ofNat, Nat.mod_eq_of_lt hn, ZMod.val_natCast]
  have hb_congr : ∀ n < 8, (b5 (Fin.ofNat 8 n)).val % 5 = b1_5n n % 5 := fun n hn ↦ by
    simp [b5, Fin.ofNat, Nat.mod_eq_of_lt hn, ZMod.val_natCast]
  have hk_congr : ∀ n < 8, (k5 (Fin.ofNat 8 n)).val % 5 = k1_5n n % 5 := fun n hn ↦ by
    simp [k5, Fin.ofNat, Nat.mod_eq_of_lt hn, ZMod.val_natCast]
  let c₀ : Fin 8 × Fin 2 → ZMod 5
    | (i, 0) => if i.1 = 0 then 1 else 0
    | (i, 1) => a5 i
  have hc₀_mem : c₀ ∈ oneGenQCCode 8 ![1, TauCeti.codewordToPoly a5] :=
    mem_dc_of_eq_circMul (circMul_e0_left a5).symm
  have hc₀_nz : c₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h (0, 0); dsimp [c₀] at h0; revert h0; decide
  have hc₀_wt : hammingNorm c₀ = 7 := by
    rw [hammingNorm_prod_fin2]
    have h0 : hammingNorm (fun i : Fin 8 ↦ c₀ (i, 0)) = 1 :=
      hammingNorm_u1 (fun i ↦ c₀ (i, 0)) (by decide) fun _ ↦ rfl
    have h1 : hammingNorm (fun i : Fin 8 ↦ c₀ (i, 1)) = 6 := by
      change hammingNorm a5 = 6
      rw [← wt8Z5_eq a5, wt8Z5_congr ha_congr]
      exact hd.1
    omega
  have hne_bot : (oneGenQCCode 8 ![1, TauCeti.codewordToPoly a5]).toAddSubgroup ≠ ⊥ := by
    intro h; apply hc₀_nz
    have : c₀ ∈ (⊥ : AddSubgroup (Fin 8 × Fin 2 → ZMod 5)) := h ▸ hc₀_mem
    exact this
  have hle : (oneGenQCCode 8 ![1, TauCeti.codewordToPoly a5] :
      Set (Fin 8 × Fin 2 → ZMod 5)).hammingMinDist ≤ 7 :=
    (Set.hammingMinDist_le_hammingNorm (zero_mem _) hc₀_mem hc₀_nz).trans_eq hc₀_wt
  have hge : 7 ≤ (oneGenQCCode 8 ![1, TauCeti.codewordToPoly a5] :
      Set (Fin 8 × Fin 2 → ZMod 5)).hammingMinDist := by
    refine (Set.le_hammingMinDist_iff_hammingNorm hne_bot).mpr fun c hc hc0 ↦ ?_
    by_contra hlt
    have hle6 : hammingNorm c ≤ 6 := by omega
    rw [hammingNorm_prod_fin2] at hle6
    let u : Fin 8 → ZMod 5 := fun i ↦ c (i, 0)
    let v : Fin 8 → ZMod 5 := fun i ↦ c (i, 1)
    change hammingNorm u + hammingNorm v ≤ 6 at hle6
    have hv : v = circMul u a5 := circMul_eq_of_mem_dc hc
    by_cases hu3 : hammingNorm u ≤ 3
    · have hu_nz : u ≠ 0 := fun h0 ↦ hc0 (by
        have hv0 : v = 0 := by rw [hv, h0]; ext k; simp [circMul]
        ext ⟨i, j⟩; fin_cases j
        · exact congrFun h0 i
        · exact congrFun hv0 i)
      have ha5_u2 : checkU2Z5 (fun n ↦ (a5 (Fin.ofNat 8 n)).val) 7 = true := by
        rw [checkU2Z5_congr ha_congr]; exact hd.2.2.2.2.2.2.2.1
      have ha5_u3 : checkU3Z5 (fun n ↦ (a5 (Fin.ofNat 8 n)).val) 7 = true := by
        rw [checkU3Z5_congr ha_congr]; exact hd.2.2.2.2.2.2.2.2.1
      exact dc_q5_u_le3_false a5 7 hu_nz hv hle6 hu3 ha5_u2 (Or.inr ha5_u3)
    · have hv2 : hammingNorm v ≤ 2 := by omega
      have hab : circMul a5 b5 = (fun k : Fin 8 ↦ if k.1 = 0 then (1 : ZMod 5) else 0) + k5 := by
        ext k; apply ZMod.val_injective
        have hk := (allN_eq_true_iff _ _).mp hd.2.2.2.1 k.1 k.2
        rw [beq_iff_eq, ← cm8Z5_congr ha_congr hb_congr k.1, cm8Z5_eq a5 b5 k] at hk
        rw [hk]
        change _ = ((if k.1 = 0 then (1 : ZMod 5) else 0) + k5 k).val
        have hlt_k : k1_5n k.1 < 5 := k1_5n_lt k.1
        by_cases h0 : k.1 = 0
        · simp [h0, k5, ZMod.val_add, ZMod.val_one]
        · simp [h0, k5]
      let e : Fin 8 → Fin 8 → ZMod 5 := fun j r ↦ if r = j then 1 else 0
      have hbasis_k : ∀ j : Fin 8,
          circMul (e j) k5 = (2 * circMul (e j) k5 0) • k5 := by
        intro j; ext k; apply ZMod.val_injective
        have hjk := (allN_eq_true_iff _ _).mp
          ((allN_eq_true_iff _ _).mp hd.2.2.2.2.1 j.1 j.2) k.1 k.2
        rw [beq_iff_eq] at hjk
        have hs_eq : ∀ n < 8, (e j (Fin.ofNat 8 n)).val % 5 =
            (if n == j.1 then 1 else 0) % 5 := fun n hn ↦ by
          have hn' : Fin.ofNat 8 n = ⟨n, hn⟩ := Fin.ext (Nat.mod_eq_of_lt hn)
          rw [hn']; by_cases hnj : n = j.1
          · have hnj' : (⟨n, hn⟩ : Fin 8) = j := Fin.ext hnj
            simp [e, hnj, ZMod.val_one]
          · have hnj' : (⟨n, hn⟩ : Fin 8) ≠ j := fun h ↦ hnj (congrArg Fin.val h)
            simp [e, hnj, hnj']
        have hm1 := cm8Z5_eq (e j) k5 k
        have hm0 := cm8Z5_eq (e j) k5 0
        rw [show (0 : Fin 8).1 = 0 from rfl] at hm0
        rw [cm8Z5_congr hs_eq hk_congr k.1] at hm1
        rw [cm8Z5_congr hs_eq hk_congr 0] at hm0
        rw [← hm1, hjk]
        change _ = (2 * circMul (e j) k5 0 * k5 k).val
        rw [ZMod.val_mul, ZMod.val_mul, show (2 : ZMod 5).val = 2 from rfl, ← hm0,
          ZMod.val_natCast_of_lt (k1_5n_lt k.1), Nat.mod_mul_mod]
      have hu_k5 : circMul u k5 = (2 * circMul u k5 0) • k5 := by
        have hu_sum : u = ∑ j : Fin 8, u j • e j := by
          ext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [hjk.symm]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        have hlin : ∀ (s : Finset (Fin 8)) (f : Fin 8 → Fin 8 → ZMod 5),
            circMul (∑ j ∈ s, f j) k5 = ∑ j ∈ s, circMul (f j) k5 := by
          intro s f; induction s using Finset.induction_on with
          | empty => ext k; simp [circMul]
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, circMul_add_left, ih, Finset.sum_insert ha]
        have hev : circMul u k5 0 = ∑ j : Fin 8, u j * circMul (e j) k5 0 := by
          conv_lhs => rw [hu_sum]
          rw [hlin, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [circMul_smul_left]; rfl
        conv_lhs => rw [hu_sum, hlin]
        rw [Finset.sum_congr rfl fun j _ ↦ by rw [circMul_smul_left, hbasis_k j, smul_smul],
          ← Finset.sum_smul]
        congr 1
        rw [hev, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      let t : ZMod 5 := -(2 * circMul u k5 0)
      have hu_eq : u = circMul v b5 + t • k5 := by
        have h1 : circMul v b5 = u + circMul u k5 := by
          rw [hv, circMul_assoc, hab, circMul_add_right, circMul_comm u, circMul_e0_left]
        rw [h1, hu_k5, add_assoc, ← add_smul, show (2 * circMul u k5 0) + t = 0 by simp [t],
          zero_smul, add_zero]
      by_cases hv0 : v = 0
      · have hu_t : u = t • k5 := by rw [hu_eq, hv0]; ext k; simp [circMul]
        have ht0 : t ≠ 0 := by
          intro h0; apply hc0; ext ⟨i, j⟩; fin_cases j
          · change u i = 0; rw [hu_t, h0, zero_smul]; rfl
          · change v i = 0; rw [hv0]; rfl
        have hw_k : hammingNorm k5 = 8 := by
          rw [← wt8Z5_eq k5, wt8Z5_congr hk_congr]; exact hd.2.2.1
        have hw_u : hammingNorm u = 8 := by rw [hu_t, hammingNorm_smul ht0 k5, hw_k]
        omega
      · obtain ⟨r, hr⟩ := Function.ne_iff.mp hv0
        let s : ZMod 5 := (v r)⁻¹
        let v' : Fin 8 → ZMod 5 := fun i ↦ s * v (i + r)
        let u' : Fin 8 → ZMod 5 := fun i ↦ s * u (i + r)
        have hs : s ≠ 0 := inv_ne_zero hr
        have hv'0 : v' 0 = 1 := by simp [v', s, inv_mul_cancel₀ hr]
        have hwv' : hammingNorm v' = hammingNorm v := hammingNorm_rotScale r hs v
        have hwu' : hammingNorm u' = hammingNorm u := hammingNorm_rotScale r hs u
        have hrot_k : ∀ i : Fin 8, k5 (i + r) = (2 * k5 r) * k5 i := by
          intro i; apply ZMod.val_injective
          have hri := (allN_eq_true_iff _ _).mp
            ((allN_eq_true_iff _ _).mp hd.2.2.2.2.2.1 r.1 r.2) i.1 i.2
          rw [beq_iff_eq] at hri
          change (k1_5n (i + r).1 : ZMod 5).val =
            (2 * (k1_5n r.1 : ZMod 5) * (k1_5n i.1 : ZMod 5)).val
          rw [Fin.val_add, ZMod.val_natCast, hri, Nat.mod_mod, ZMod.val_mul, ZMod.val_mul,
            show (2 : ZMod 5).val = 2 from rfl,
            ZMod.val_natCast_of_lt (k1_5n_lt r.1), ZMod.val_natCast_of_lt (k1_5n_lt i.1),
            Nat.mod_mul_mod]
        let t' : ZMod 5 := s * t * (2 * k5 r)
        have hu'_eq : u' = circMul v' b5 + t' • k5 := by
          ext i; dsimp [u']
          have hvb := congrFun (circMul_rotScale r s (rfl : circMul v b5 = circMul v b5)) i
          rw [hu_eq]; dsimp; rw [mul_add, hvb, hrot_k i]; dsimp [t']; ring
        have hv_eval : ∑ k : Fin 8, v k * (2 : ZMod 5) ^ k.1 = 0 := by
          have hrm : toRm 8 (TauCeti.codewordToPoly v) =
              toRm 8 (TauCeti.codewordToPoly u * TauCeti.codewordToPoly a5) := by
            rw [toRm_codewordToPoly_mul, ← hv]
          rw [toRm_eq_iff_dvd_sub] at hrm
          obtain ⟨q, hq⟩ := hrm
          have hev := congrArg (Polynomial.eval (2 : ZMod 5)) hq
          have hx8 : ((X ^ 8 - 1 : (ZMod 5)[X])).eval 2 = 0 := by
            simp only [eval_sub, eval_pow, eval_X, eval_one]; decide
          have ha2 : (TauCeti.codewordToPoly a5).eval 2 = 0 := by
            rw [ha1_eq]; dsimp [a₁]
            simp only [eval_add, eval_mul, eval_ofNat, eval_pow, eval_X]; decide
          simp only [eval_sub, eval_mul, hx8, mul_zero, sub_zero, zero_mul, ha2,
            TauCeti.eval_codewordToPoly] at hev
          exact hev
        have hv'_eval : ∑ k : Fin 8, v' k * (2 : ZMod 5) ^ k.1 = 0 := by
          have h2_8 : (2 : ZMod 5) ^ 8 = 1 := by decide
          have hpow : ∀ n : ℕ, (2 : ZMod 5) ^ (n % 8) = (2 : ZMod 5) ^ n := fun n ↦ by
            conv_rhs => rw [← Nat.div_add_mod n 8, pow_add, pow_mul, h2_8, one_pow, one_mul]
          have hsum : (2 : ZMod 5) ^ r.1 * ∑ k : Fin 8, v' k * (2 : ZMod 5) ^ k.1 =
              s * ∑ j : Fin 8, v j * (2 : ZMod 5) ^ j.1 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun k ↦ ?_
            change (2 : ZMod 5) ^ r.1 * (s * v (k + r) * (2 : ZMod 5) ^ k.1) =
              s * (v (k + r) * (2 : ZMod 5) ^ (k + r).1)
            rw [Fin.val_add, hpow (k.1 + r.1), pow_add]; ring
          rw [hv_eval, mul_zero] at hsum
          exact mul_eq_zero.mp hsum |>.resolve_left (pow_ne_zero _ (by decide))
        rcases eq_u2_of_hammingNorm_le_two hv'0 (by omega) with he0 | ⟨i, c, hi0, hc0, hu2f⟩
        · have h1 : ∑ k : Fin 8, v' k * (2 : ZMod 5) ^ k.1 = 1 := by
            rw [Finset.sum_eq_single 0]
            · simp [hv'0]
            · intro k _ hk0; simp [he0 k, show k.1 ≠ 0 from fun e ↦ hk0 (Fin.ext e)]
            · intro h; exact absurd (Finset.mem_univ 0) h
          rw [h1] at hv'_eval; exact absurd hv'_eval (by decide)
        · obtain ⟨cn, hcn, rfl⟩ := z5_nz_exists hc0
          have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
          have hv'_sum : ∑ k : Fin 8, v' k * (2 : ZMod 5) ^ k.1 =
              1 + ((cn + 1 : ℕ) : ZMod 5) * (2 : ZMod 5) ^ i.1 := by
            have hsum_pair : ∑ k : Fin 8, v' k * (2 : ZMod 5) ^ k.1 =
                v' 0 * (2 : ZMod 5) ^ (0 : Fin 8).1 + v' i * (2 : ZMod 5) ^ i.1 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 8)),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩),
                Finset.sum_eq_zero]
              · ring
              · intro k hk
                rw [Finset.mem_erase, Finset.mem_erase] at hk
                simp [hu2f k, show k.1 ≠ 0 from fun e ↦ hk.2.1 (Fin.ext e),
                  show k.1 ≠ i.1 from fun e ↦ hk.1 (Fin.ext e)]
            rw [hsum_pair, hv'0, hu2f i]; simp [hi_pos.ne']
          rw [hv'_eval] at hv'_sum
          have hcond_nat : (1 + (cn + 1) * ((2 ^ i.1) % 5)) % 5 = 0 := by
            have hz : ((1 + (cn + 1) * ((2 ^ i.1) % 5) : ℕ) : ZMod 5) = 0 := by
              rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow,
                Nat.cast_ofNat]
              exact hv'_sum.symm
            have hval := congrArg ZMod.val hz
            rw [ZMod.val_natCast, ZMod.val_zero] at hval
            exact hval
          have hchk := hd.2.2.2.2.2.2.2.2.2.1
          rw [checkB1Z5, allN_eq_true_iff] at hchk
          have hchk' := (allN_eq_true_iff _ _).mp (hchk (i.1 - 1) (by omega)) cn hcn
          rw [show i.1 - 1 + 1 = i.1 by omega] at hchk'
          split_ifs at hchk' with hcond_if
          swap; · exact absurd (beq_iff_eq.mpr hcond_nat) hcond_if
          rw [allN_eq_true_iff] at hchk'
          have hchk'' := hchk' t'.val (ZMod.val_lt t')
          rw [decide_eq_true_eq] at hchk''
          have hvn : ∀ n < 8, (v' (Fin.ofNat 8 n)).val % 5 = u2Z5n i.1 (cn + 1) n % 5 :=
            fun n hn ↦ by
              rw [hu2f, u2Z5n, show (Fin.ofNat 8 n).1 = n from Nat.mod_eq_of_lt hn]
              by_cases h0 : n = 0 <;> by_cases hi : n = i.1
              · exfalso; exact hi0 (Fin.ext (by omega))
              · simp [h0, ZMod.val_one]
              · have h_lhs : (if i.1 = 0 then (1 : ZMod 5) else
                    if i.1 = i.1 then ((cn + 1 : ℕ) : ZMod 5) else 0) =
                    ((cn + 1 : ℕ) : ZMod 5) := by simp [hi_pos.ne']
                rw [hi, h_lhs, ZMod.val_natCast_of_lt (by omega : cn + 1 < 5)]; simp [hi_pos.ne']
              · simp [h0, hi]
          have hu'_wt : hammingNorm u' =
              wt8Z5 (fun k ↦ (cm8Z5 (u2Z5n i.1 (cn + 1)) b1_5n k + t'.val * k1_5n k) % 5) := by
            rw [← wt8Z5_eq u']
            exact wt8Z5_congr fun n hn ↦ by
              have hn' : Fin.ofNat 8 n = ⟨n, hn⟩ := Fin.ext (Nat.mod_eq_of_lt hn)
              rw [hn', hu'_eq]
              change (circMul v' b5 ⟨n, hn⟩ + t' * k5 ⟨n, hn⟩).val % 5 = _
              have h1 : (circMul v' b5 ⟨n, hn⟩).val = cm8Z5 (u2Z5n i.1 (cn + 1)) b1_5n n := by
                rw [← cm8Z5_eq v' b5 ⟨n, hn⟩]; exact cm8Z5_congr hvn hb_congr n
              have hk5_val : (k5 ⟨n, hn⟩).val = k1_5n n := by
                change ((k1_5n n : ZMod 5)).val = k1_5n n
                exact ZMod.val_natCast_of_lt (k1_5n_lt n)
              rw [ZMod.val_add, Nat.mod_mod, ZMod.val_mul, hk5_val, h1, Nat.add_mod_mod]
              simp only [Nat.mod_mod]
          have hv'_wt : hammingNorm v' = 2 := hammingNorm_u2 v' hi0 hc0 hu2f
          omega
  exact le_antisymm hle hge

end

end Papers.arxiv_2307_05449
