module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bonatto, "Two Galois connections for
   left quasigroups", arXiv:2311.14574, https://arxiv.org/abs/2311.14574. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14574.GaloisConnections
public import Papers.arxiv_2311_14574.Commutator

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Nilpotent Idempotent Left Quasigroups Having CDSg

Formalization of Section 3.2 (`Nilpotent left quasigroups having CDSg`) of Marco Bonatto's
*Two Galois connections for left quasigroups* (`arXiv:2311.14574`, `Galois_3.tex:1262-1333`),
together with direct proofs of the cited external reconstruction and extension results, sharp
repairs for Corollary `\ref{factor of FG 2}`, Lemma `\ref{CDSg for affine}`, and Theorem
`\ref{nilpotent CDSg_0}`, a standard-Lean-axioms refutation of the literal `(i) → (ii)`
implication of Theorem `\ref{nilpotent CDSg_0}` via `CounterEx6`, and a nontrivial joint witness.

## Main declarations

- `HasCDSg.quot_of_isSharp`, `IsSharp.and_hasCDSg_quot`: sharp quotient-preservation theorems
  for CDSg under `IsSharp Q ∧ HasCDSg Q` (repairing Corollary `\ref{factor of FG 2}`).
- `kerProj₁BlockEquivAffineLQ`, `kerProj₁_block_mulEquiv_affineLQ_of_isIdempotent`,
  `kerProj₁_block_isQuandle`: isomorphism of blocks of $\ker p_1$ on idempotent central
  extensions with the affine quandle $\mathrm{Aff}(A, 1 - f, f, 0)$ (`Galois_3.tex:1266`).
- `isSuperconnected_affineLQ_of_isSharp`, `isSuperconnected_affineLQ_of_isSharp'`: sharp repair
  of Lemma `\ref{CDSg for affine}` replacing `HasCDOs` by `IsSharp`.
- `centralExt_of_semiregular_quandle`: elementary direct proof of `[CP, Proposition 7.9]`
  reconstructing a semiregular quandle as a central extension over `Quot α`.
- `isSuperconnected_of_quot_of_blocks`: elementary direct proof of `[Super, Corollary 1.12]`
  for idempotent left quasigroups.
- `isLatin_affineLQ_of_isSuperconnected`, `isLatin_centralExt_of_isLatin_of_isLatin_fiber`:
  elementary direct proofs of `[Super, Theorem 2.15]` in the affine and central-extension cases.
- `hasCDSg_of_isSemiregular_of_isSuperconnected_of_isLatin_of_isQuandle`,
  `isSharp_and_hasCDSg_of_isSemiregular_of_isSuperconnected_of_isLatin_of_isQuandle`,
  `nilpotent_idempotent_sharp_cdsg_iff`: sound `(ii) → (i)` implication and sharp repair of
  Theorem `\ref{nilpotent CDSg_0}`.
- `CounterEx6.isNilpotentOfLength_two`, `CounterEx6.isNilpotent`, `CounterEx6.not_isSemiregular`,
  `CounterEx6.not_isSuperconnected`, `CounterEx6.not_isLatin`, `CounterEx6.not_isQuandle`,
  `refuted_nilpotent_cdsg_i_imp_ii`: verification that `CounterEx6` is nilpotent of length `2`
  with `HasCDSg`, refuting literal `(i) → (ii)` of Theorem `\ref{nilpotent CDSg_0}`.
- `exists_nontrivial_nilpotent_sharp_cdsg_quandle`: non-vacuity witness on
  $\mathrm{Aff}(\mathbb{Z}_3, 2, -1, 0)$.

## Source correspondence

- `Galois_3.tex:638-640` (`\label{factor of FG 2}` repair): `HasCDSg.quot_of_isSharp`,
  `IsSharp.and_hasCDSg_quot`.
- `Galois_3.tex:1266`: `kerProj₁BlockEquivAffineLQ`,
  `kerProj₁_block_mulEquiv_affineLQ_of_isIdempotent`, `kerProj₁_block_isQuandle`.
- `Galois_3.tex:1270-1272`: `isSuperconnected_affineLQ_of_isSharp`,
  `isSuperconnected_affineLQ_of_isSharp'`.
- `Galois_3.tex:1290-1328`:
  `centralExt_of_semiregular_quandle`, `isSuperconnected_of_quot_of_blocks`,
  `isLatin_affineLQ_of_isSuperconnected`, `isLatin_centralExt_of_isLatin_of_isLatin_fiber`,
  `hasCDSg_of_isSemiregular_of_isSuperconnected_of_isLatin_of_isQuandle`,
  `isSharp_and_hasCDSg_of_isSemiregular_of_isSuperconnected_of_isLatin_of_isQuandle`,
  `nilpotent_idempotent_sharp_cdsg_iff`, `refuted_nilpotent_cdsg_i_imp_ii`,
  `exists_nontrivial_nilpotent_sharp_cdsg_quandle`.

## Formalization Notes

- `Galois_3.tex:1270-1272`: the literal hypothesis `HasCDOs E` does
  not yield $\alpha_N = \mathcal{O}_{\mathrm{Dis}_{\alpha_N}}$; requiring `IsSharp E` suffices
  (`isSuperconnected_affineLQ_of_isSharp`).
- `Galois_3.tex:1290-1303`: `CounterEx6` is idempotent, nilpotent
  of length `2`, and has `HasCDSg`, yet fails semiregularity, superconnectedness, latinness, and
  the quandle property (`refuted_nilpotent_cdsg_i_imp_ii`); adding `IsSharp Q` to `(i)` restores
  equivalence (`nilpotent_idempotent_sharp_cdsg_iff`).
-/

public section

universe u v

namespace Papers.arxiv_2311_14574

open FirstOrder FirstOrder.Language
open AffineLQ (oneSubEnd)

/-! ### Transport Helpers and Idempotent Quotient Class Utility -/

section Helpers

/-- In an idempotent left quasigroup `Q`, every congruence class `[x]_α` is an idempotent element
of `Quot α`, making `Subalgebra.ofIdempotentClass` applicable. -/
theorem quotMk_mul_self_of_isIdempotent {Q : Type*} [LeftQuasigroup Q]
    (hid : Quasigroup.IsIdempotent Q) (α : Con Q) (x : Q) :
    quotMk α x * quotMk α x = quotMk α x := by
  rw [quotMk_mul, hid x]

/-- Sharp repair of `Corollary \ref{factor of FG 2}` (`Galois_3.tex:638-640`): combining
`IsSharp Q` with `HasCDSg Q` ensures every quotient `Quot α` retains `HasCDSg`. -/
theorem HasCDSg.quot_of_isSharp {Q : Type*} [LeftQuasigroup Q] (hcdsg : HasCDSg Q)
    (hsharp : IsSharp Q) (α : Con Q) : HasCDSg (Quot α) := by
  have hquot : ∀ η : Con (Quot α), IsFaithful (Quot η) :=
    all_quot_isFaithful_of_surjective (quotMk α) (quotMk_surjective α)
      (hcdsg.all_quot_isFaithful_of_isSharp hsharp)
  have hO : ∀ N : Admissible (Quot α),
      (orbitCongruence N).toSetoid = cayleySetoid N.toSubgroup :=
    ((cayley_orbit_eq_cayleySetoid_tfae (Quot α)).out 3 1).mp hquot
  have hD : ∀ η : Con (Quot α), disRelCon η = disUpperCon η := fun η ↦ by
    have hsh := isSharp_iff_orbit_disRel_and_disUpper.mp (hsharp.quot α) η
    have hcdo := (hcdsg.hasCDOs_of_isSharp hsharp).quot α
    rw [← hcdo.2 (disRelCon η), ← hcdo.2 (disUpperCon η), hsh.1, hsh.2]
  exact cdsg_of_orbit_eq_cayley_and_disRel_eq_disUpper hO hD

/-- Combined sharp quotient preservation: `IsSharp Q ∧ HasCDSg Q` descends to every quotient
`Quot α` (`Galois_3.tex:638-640`). -/
theorem IsSharp.and_hasCDSg_quot {Q : Type*} [LeftQuasigroup Q] (hsharp : IsSharp Q)
    (hcdsg : HasCDSg Q) (α : Con Q) : IsSharp (Quot α) ∧ HasCDSg (Quot α) :=
  ⟨hsharp.quot α, hcdsg.quot_of_isSharp hsharp α⟩

/-- Every block of $\ker p_1$ in an idempotent central extension
$\mathrm{Aff}(Q, A, 1 - f, f, \theta)$ is isomorphic to the affine quandle
$\mathrm{Aff}(A, 1 - f, f, 0)$ (`Galois_3.tex:1266`). -/
@[expose] def kerProj₁BlockEquivAffineLQ {Q : Type u} {A : Type v}
    [LeftQuasigroup Q] [AddCommGroup A] {f : A ≃+ A} {θ : Q → Q → A}
    (hidQ : Quasigroup.IsIdempotent Q) (p : CentralExt Q A (oneSubEnd f) f θ)
    (hθ : θ p.fst p.fst = 0) :
    Subalgebra.ofIdempotentClass (by
      rw [quotMk_mul, quotMk_eq_iff, Con.ker_rel, CentralExt.proj₁_apply, CentralExt.proj₁_apply,
        CentralExt.fst_mul]
      exact hidQ p.fst :
      quotMk (Con.ker (CentralExt.proj₁ : CentralExt Q A (oneSubEnd f) f θ →ₙ* Q)) p *
          quotMk (Con.ker (CentralExt.proj₁ : CentralExt Q A (oneSubEnd f) f θ →ₙ* Q)) p =
        quotMk (Con.ker (CentralExt.proj₁ : CentralExt Q A (oneSubEnd f) f θ →ₙ* Q)) p) ≃*
      AffineLQ A (oneSubEnd f) f 0 where
  toFun q := ⟨q.1.snd⟩
  invFun a := ⟨⟨p.fst, a.val⟩, rfl⟩
  left_inv q := Subtype.ext (CentralExt.ext (q.2 : p.fst = q.1.fst) rfl)
  right_inv _ := rfl
  map_mul' q₁ q₂ := by
    ext
    have h₁ : q₁.1.fst = p.fst := (q₁.2 : p.fst = q₁.1.fst).symm
    have h₂ : q₂.1.fst = p.fst := (q₂.2 : p.fst = q₂.1.fst).symm
    change oneSubEnd f q₁.1.snd + f q₂.1.snd + θ q₁.1.fst q₂.1.fst =
      oneSubEnd f q₁.1.snd + f q₂.1.snd + 0
    rw [h₁, h₂, hθ, add_zero]

/-- Specialization of `kerProj₁BlockEquivAffineLQ` under global idempotence of the central
extension (`Galois_3.tex:1266`). -/
theorem kerProj₁_block_mulEquiv_affineLQ_of_isIdempotent {Q : Type u} {A : Type v}
    [LeftQuasigroup Q] [Nonempty Q] [AddCommGroup A] {f : A ≃+ A} {θ : Q → Q → A}
    (hid : Quasigroup.IsIdempotent (CentralExt Q A (oneSubEnd f) f θ))
    (p : CentralExt Q A (oneSubEnd f) f θ) :
    Nonempty (Subalgebra.ofIdempotentClass (by
      rw [quotMk_mul, quotMk_eq_iff, Con.ker_rel, CentralExt.proj₁_apply, CentralExt.proj₁_apply,
        CentralExt.fst_mul]
      exact (CentralExt.isIdempotent_iff.mp hid).1 p.fst :
      quotMk (Con.ker (CentralExt.proj₁ : CentralExt Q A (oneSubEnd f) f θ →ₙ* Q)) p *
          quotMk (Con.ker (CentralExt.proj₁ : CentralExt Q A (oneSubEnd f) f θ →ₙ* Q)) p =
        quotMk (Con.ker (CentralExt.proj₁ : CentralExt Q A (oneSubEnd f) f θ →ₙ* Q)) p) ≃*
      AffineLQ A (oneSubEnd f) f 0) :=
  ⟨kerProj₁BlockEquivAffineLQ (CentralExt.isIdempotent_iff.mp hid).1 p
    ((CentralExt.isIdempotent_iff.mp hid).2.2 p.fst)⟩

/-- Every block of $\ker p_1$ in an idempotent central extension is a quandle
(`Galois_3.tex:1266`). -/
theorem kerProj₁_block_isQuandle {Q : Type u} {A : Type v}
    [LeftQuasigroup Q] [Nonempty Q] [AddCommGroup A] {f : A ≃+ A} {θ : Q → Q → A}
    (hid : Quasigroup.IsIdempotent (CentralExt Q A (oneSubEnd f) f θ))
    (p : CentralExt Q A (oneSubEnd f) f θ) :
    IsQuandle (Subalgebra.ofIdempotentClass (by
      rw [quotMk_mul, quotMk_eq_iff, Con.ker_rel, CentralExt.proj₁_apply, CentralExt.proj₁_apply,
        CentralExt.fst_mul]
      exact (CentralExt.isIdempotent_iff.mp hid).1 p.fst :
      quotMk (Con.ker (CentralExt.proj₁ : CentralExt Q A (oneSubEnd f) f θ →ₙ* Q)) p *
          quotMk (Con.ker (CentralExt.proj₁ : CentralExt Q A (oneSubEnd f) f θ →ₙ* Q)) p =
        quotMk (Con.ker (CentralExt.proj₁ : CentralExt Q A (oneSubEnd f) f θ →ₙ* Q)) p)) := by
  obtain ⟨e⟩ := kerProj₁_block_mulEquiv_affineLQ_of_isIdempotent hid p
  refine ⟨fun x y z ↦ e.injective ?_, fun x ↦ e.injective ?_⟩
  · simp only [map_mul, AffineLQ.ext_iff, AffineLQ.val_mul, map_add, map_sub, map_zero,
      AffineLQ.oneSubEnd_apply]; abel
  · simp only [map_mul, AffineLQ.ext_iff, AffineLQ.val_mul, AffineLQ.oneSubEnd_apply]; abel

private lemma mulEquiv_map_zpow_leftMulGen {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) (a z : Q₁) (k : ℤ) :
    e ((leftMulGen a ^ k).1 z) = (leftMulGen (e a) ^ k).1 (e z) := by
  have hnat : ∀ (n : ℕ) (w : Q₁), e ((leftMulGen a ^ n).1 w) = (leftMulGen (e a) ^ n).1 (e w) :=
    fun n w ↦ by
      induction n generalizing w with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ']
        change e (a * (leftMulGen a ^ n).1 w) = e a * (leftMulGen (e a) ^ n).1 (e w)
        rw [e.map_mul, ih]
  have hneg : ∀ (n : ℕ) (w : Q₁),
      e (((leftMulGen a)⁻¹ ^ n).1 w) = ((leftMulGen (e a))⁻¹ ^ n).1 (e w) := fun n w ↦ by
    induction n generalizing w with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change e (LeftQuasigroup.ldiv a (((leftMulGen a)⁻¹ ^ n).1 w)) =
        LeftQuasigroup.ldiv (e a) (((leftMulGen (e a))⁻¹ ^ n).1 (e w))
      rw [show ∀ x y, e (LeftQuasigroup.ldiv x y) = LeftQuasigroup.ldiv (e x) (e y) from
        fun x y ↦ MulHom.map_ldiv e.toMulHom x y, ih]
  cases k with
  | ofNat n => simpa using hnat n z
  | negSucc n => simpa only [zpow_negSucc, inv_pow] using hneg (n + 1) z

private lemma mulEquiv_map_prod_zpow {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) (xs : List (Q₁ × ℤ)) (z : Q₁) :
    e ((xs.map fun p ↦ leftMulGen p.1 ^ p.2).prod.1 z) =
      ((xs.map fun p ↦ leftMulGen (e p.1) ^ p.2).prod.1 (e z)) := by
  induction xs generalizing z with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.map_cons, List.prod_cons]
    change e ((leftMulGen p.1 ^ p.2).1 ((xs.map fun q ↦ leftMulGen q.1 ^ q.2).prod.1 z)) =
      (leftMulGen (e p.1) ^ p.2).1 ((xs.map fun q ↦ leftMulGen (e q.1) ^ q.2).prod.1 (e z))
    rw [mulEquiv_map_zpow_leftMulGen, ih]

private lemma isConnectedBy_dis_of_mulEquiv {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) (hc : IsConnectedBy Q₁ (dis Q₁)) :
    IsConnectedBy Q₂ (dis Q₂) := by
  rw [isConnectedBy_iff] at hc ⊢
  intro y₁ y₂
  obtain ⟨x₁, rfl⟩ := e.surjective y₁
  obtain ⟨x₂, rfl⟩ := e.surjective y₂
  obtain ⟨d, hd, hdx⟩ := hc x₁ x₂
  obtain ⟨n, a, k, hsum, rfl⟩ := mem_dis_iff_exists_prod_zpow.mp hd
  let d' : lmlt Q₂ := (List.ofFn fun i : Fin n ↦ leftMulGen (e (a i)) ^ k i).prod
  have hd' : d' ∈ dis Q₂ := mem_dis_iff_exists_prod_zpow.mpr ⟨n, fun i ↦ e (a i), k, hsum, rfl⟩
  refine ⟨d', hd', ?_⟩
  have heq : (List.ofFn fun i : Fin n ↦ leftMulGen (e (a i)) ^ k i) =
      (List.ofFn fun i : Fin n ↦ (a i, k i)).map fun p ↦ leftMulGen (e p.1) ^ p.2 := by
    simp [List.map_ofFn, Function.comp_def]
  have heq1 : (List.ofFn fun i : Fin n ↦ leftMulGen (a i) ^ k i) =
      (List.ofFn fun i : Fin n ↦ (a i, k i)).map fun p ↦ leftMulGen p.1 ^ p.2 := by
    simp [List.map_ofFn, Function.comp_def]
  rw [hdx]
  dsimp only [d']
  rw [heq, heq1, ← mulEquiv_map_prod_zpow]

private lemma isLatin_of_mulEquiv {Q₁ : Type u} {Q₂ : Type v}
    [LeftQuasigroup Q₁] [LeftQuasigroup Q₂] (e : Q₁ ≃* Q₂) (hl : IsLatin Q₁) : IsLatin Q₂ := by
  intro y₂
  have hcomp : (fun x₂ : Q₂ ↦ x₂ * y₂) = e ∘ (fun x₁ : Q₁ ↦ x₁ * e.symm y₂) ∘ e.symm := by
    ext x₂; simp [e.map_mul]
  rw [hcomp]
  exact e.bijective.comp ((hl (e.symm y₂)).comp e.symm.bijective)

end Helpers

/-! ### Sharp Repair of `Lem \ref{CDSg for affine}` (`Galois_3.tex:1270-1272`) -/

section AffineFiberSuperconnected

private def affineTranslateEquiv {A : Type u} [AddCommGroup A] (f : A ≃+ A) (c : A) :
    AffineLQ A (oneSubEnd f) f 0 ≃* AffineLQ A (oneSubEnd f) f 0 where
  toFun x := ⟨x.val + c⟩
  invFun x := ⟨x.val - c⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_mul' x y := by
    ext
    simp only [AffineLQ.val_mul, AffineLQ.oneSubEnd_apply, map_add, add_zero]
    abel

private lemma affine_leftMulGen_conj_shift {A : Type u} [AddCommGroup A] {f : A ≃+ A}
    {S : Subalgebra (AffineLQ A (oneSubEnd f) f 0)} (s : S)
    (σ : S → S) (v : A) (hσ : ∀ z : S, (σ z).1.val = z.1.val + v) (z : S) :
    ((leftMulGen s).1 (σ ((leftMulGen s)⁻¹.1 z))).1.val = z.1.val + f v := by
  change (s.1 * (σ ⟨LeftQuasigroup.ldiv s.1 z.1, S.ldiv_mem s.2 z.2⟩).1).val = _
  rw [AffineLQ.val_mul, hσ, AffineLQ.val_ldiv, AffineLQ.oneSubEnd_apply]
  simp only [sub_zero, map_add, AddEquiv.apply_symm_apply, add_zero]
  abel

private lemma affine_leftMulGen_inv_conj_shift {A : Type u} [AddCommGroup A] {f : A ≃+ A}
    {S : Subalgebra (AffineLQ A (oneSubEnd f) f 0)} (s : S)
    (σ : S → S) (v : A) (hσ : ∀ z : S, (σ z).1.val = z.1.val + v) (z : S) :
    ((leftMulGen s)⁻¹.1 (σ ((leftMulGen s).1 z))).1.val = z.1.val + f.symm v := by
  change (LeftQuasigroup.ldiv s.1 (σ ⟨s.1 * z.1, S.mul_mem s.2 z.2⟩).1).val = _
  rw [AffineLQ.val_ldiv, hσ, AffineLQ.val_mul, AffineLQ.oneSubEnd_apply]
  have heq : (s.1.val - f s.1.val + f z.1.val + 0 + v) - (s.1.val - f s.1.val) - 0 =
      f z.1.val + v := by abel
  rw [heq, map_add, AddEquiv.symm_apply_apply]

private lemma affine_lmlt_conj_shift {A : Type u} [AddCommGroup A] {f : A ≃+ A}
    (S : Subalgebra (AffineLQ A (oneSubEnd f) f 0)) (k : lmlt S) :
    ∃ m : ℤ,
      (∀ (σ : S → S) (v : A), (∀ z : S, (σ z).1.val = z.1.val + v) →
        ∀ z : S, (k.1 (σ (k⁻¹.1 z))).1.val = z.1.val + (f.toEquiv ^ m) v) ∧
      (∀ (σ : S → S) (v : A), (∀ z : S, (σ z).1.val = z.1.val + v) →
        ∀ z : S, (k⁻¹.1 (σ (k.1 z))).1.val = z.1.val + (f.toEquiv ^ (-m)) v) := by
  induction k using lmlt_induction with
  | hgen s =>
    exact ⟨1, fun σ v hσ z ↦ by simpa using affine_leftMulGen_conj_shift s σ v hσ z,
      fun σ v hσ z ↦ by simpa using affine_leftMulGen_inv_conj_shift s σ v hσ z⟩
  | hone =>
    exact ⟨0, fun σ v hσ z ↦ by simpa using hσ z, fun σ v hσ z ↦ by simpa using hσ z⟩
  | hmul a b iha ihb =>
    obtain ⟨ma, ha₁, ha₂⟩ := iha; obtain ⟨mb, hb₁, hb₂⟩ := ihb
    refine ⟨ma + mb, fun σ v hσ z ↦ ?_, fun σ v hσ z ↦ ?_⟩
    · have h1 : ((a * b).1 (σ ((a * b)⁻¹.1 z))).1.val =
          (a.1 (b.1 (σ (b⁻¹.1 (a⁻¹.1 z))))).1.val := by rw [mul_inv_rev]; rfl
      rw [h1, ha₁ (fun w ↦ b.1 (σ (b⁻¹.1 w))) ((f.toEquiv ^ mb) v) (hb₁ σ v hσ) z,
        zpow_add, Equiv.Perm.mul_apply]
    · have h1 : ((a * b)⁻¹.1 (σ ((a * b).1 z))).1.val =
          (b⁻¹.1 (a⁻¹.1 (σ (a.1 (b.1 z))))).1.val := by rw [mul_inv_rev]; rfl
      rw [h1, hb₂ (fun w ↦ a⁻¹.1 (σ (a.1 w))) ((f.toEquiv ^ (-ma)) v) (ha₂ σ v hσ) z,
        neg_add, add_comm (-ma) (-mb), zpow_add, Equiv.Perm.mul_apply]
  | hinv _ iha =>
    obtain ⟨ma, ha₁, ha₂⟩ := iha
    exact ⟨-ma, ha₂, fun σ v hσ z ↦ by simpa only [neg_neg, inv_inv] using ha₁ σ v hσ z⟩

private lemma affine_leftMulGen_mul_inv_shift {A : Type u} [AddCommGroup A] {f : A ≃+ A}
    {S : Subalgebra (AffineLQ A (oneSubEnd f) f 0)} (p q z : S) :
    ((leftMulGen p * (leftMulGen q)⁻¹).1 z).1.val = z.1.val + oneSubEnd f (p.1.val - q.1.val) := by
  change (p.1 * LeftQuasigroup.ldiv q.1 z.1).val = _
  rw [AffineLQ.val_mul, AffineLQ.val_ldiv]
  simp only [AffineLQ.oneSubEnd_apply, sub_zero, add_zero, map_sub, AddEquiv.apply_symm_apply]
  abel

private lemma oneSubEnd_zpow_comm {A : Type u} [AddCommGroup A] (f : A ≃+ A) (m : ℤ) (a : A) :
    (f.toEquiv ^ m) (oneSubEnd f a) = oneSubEnd f ((f.toEquiv ^ m) a) := by
  have h1 : ∀ x : A, f (oneSubEnd f x) = oneSubEnd f (f x) := fun x ↦ by
    simp only [AffineLQ.oneSubEnd_apply, map_sub]
  have h2 : ∀ x : A, f.symm (oneSubEnd f x) = oneSubEnd f (f.symm x) := fun x ↦ by
    simp only [AffineLQ.oneSubEnd_apply, map_sub, AddEquiv.symm_apply_apply,
      AddEquiv.apply_symm_apply]
  have hnat : ∀ (n : ℕ) (x : A), (f.toEquiv ^ n) (oneSubEnd f x) =
      oneSubEnd f ((f.toEquiv ^ n) x) := fun n ↦ by
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      exact h1 _
  have hneg : ∀ (n : ℕ) (x : A), (f.toEquiv⁻¹ ^ n) (oneSubEnd f x) =
      oneSubEnd f ((f.toEquiv⁻¹ ^ n) x) := fun n ↦ by
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      exact h2 _
  cases m with
  | ofNat n => simpa using hnat n a
  | negSucc n => simpa only [zpow_negSucc, ← inv_pow] using hneg (n + 1) a

private lemma affine_dis_shift_mem_map {A : Type u} [AddCommGroup A] {f : A ≃+ A}
    (S : Subalgebra (AffineLQ A (oneSubEnd f) f 0))
    (N : AddSubgroup A) (hSN : ∀ s : S, s.1.val ∈ N)
    (hfN : N.map f.toAddMonoidHom = N)
    {d : lmlt S} (hd : d ∈ dis S) :
    ∃ u ∈ N, ∀ z : S, (d.1 z).1.val = z.1.val + oneSubEnd f u := by
  have hf_iff := (CentralExt.fiberCon_map_eq_iff N).mp hfN
  have hzpow : ∀ (m : ℤ) (a : A), a ∈ N → (f.toEquiv ^ m) a ∈ N := fun m a ha ↦ by
    have hnat : ∀ n : ℕ, (f.toEquiv ^ n) a ∈ N := fun n ↦ by
      induction n with
      | zero => simpa using ha
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (hf_iff _).mp ih
    have hneg : ∀ n : ℕ, (f.toEquiv⁻¹ ^ n) a ∈ N := fun n ↦ by
      induction n with
      | zero => simpa using ha
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (hf_iff _).mpr (by simpa using ih)
    cases m with
    | ofNat n => simpa using hnat n
    | negSucc n => simpa only [zpow_negSucc, ← inv_pow] using hneg (n + 1)
  rw [dis_def, disRel_def] at hd
  induction hd using Subgroup.closure_induction with
  | mem _ hm =>
    rcases hm with ⟨k, p, q, _, rfl⟩
    obtain ⟨m, hm₁, _⟩ := affine_lmlt_conj_shift S k
    refine ⟨(f.toEquiv ^ m) (p.1.val - q.1.val), hzpow m _ (N.sub_mem (hSN p) (hSN q)),
      fun z ↦ ?_⟩
    have hassoc : k * leftMulGen p * (leftMulGen q)⁻¹ * k⁻¹ =
        k * (leftMulGen p * (leftMulGen q)⁻¹) * k⁻¹ := by group
    rw [hassoc]
    change (k.1 ((leftMulGen p * (leftMulGen q)⁻¹).1 (k⁻¹.1 z))).1.val = _
    rw [hm₁ _ (oneSubEnd f (p.1.val - q.1.val)) (affine_leftMulGen_mul_inv_shift p q) z,
      oneSubEnd_zpow_comm]
  | one => exact ⟨0, N.zero_mem, fun z ↦ by simp⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨u, hu, h1⟩ := iha; obtain ⟨v, hv, h2⟩ := ihb
    refine ⟨u + v, N.add_mem hu hv, fun z ↦ ?_⟩
    change (a.1 (b.1 z)).1.val = _
    rw [h1 (b.1 z), h2 z, map_add]
    abel
  | inv a _ iha =>
    obtain ⟨u, hu, h1⟩ := iha
    refine ⟨-u, N.neg_mem hu, fun z ↦ ?_⟩
    have hact : a.1 (a⁻¹.1 z) = z := by
      change (a * a⁻¹).1 z = z; rw [mul_inv_cancel]; rfl
    have h2 := h1 (a⁻¹.1 z)
    rw [hact] at h2
    rw [map_neg, h2]
    abel

private lemma affine_exists_dis_shift_of_mem_closure {A : Type u} [AddCommGroup A] {f : A ≃+ A}
    {S : Subalgebra (AffineLQ A (oneSubEnd f) f 0)} (h0 : (⟨0⟩ : AffineLQ A (oneSubEnd f) f 0) ∈ S)
    {u : A} (hu : u ∈ AddSubgroup.closure {v : A | (⟨v⟩ : AffineLQ A (oneSubEnd f) f 0) ∈ S}) :
    ∃ d ∈ dis S, ∀ z : S, (d.1 z).1.val = z.1.val + oneSubEnd f u := by
  refine AddSubgroup.closure_induction
    (p := fun w _ ↦ ∃ d ∈ dis S, ∀ z : S, (d.1 z).1.val = z.1.val + oneSubEnd f w)
    ?_ ?_ ?_ ?_ hu
  · rintro v hv
    refine ⟨leftMulGen ⟨⟨v⟩, hv⟩ * (leftMulGen ⟨⟨0⟩, h0⟩)⁻¹,
      leftMulGen_mul_inv_mem_disRel trivial, fun z ↦ ?_⟩
    simpa using affine_leftMulGen_mul_inv_shift ⟨⟨v⟩, hv⟩ ⟨⟨0⟩, h0⟩ z
  · exact ⟨1, (dis S).one_mem, fun z ↦ by simp⟩
  · rintro w₁ w₂ _ _ ⟨d₁, hd₁, h1⟩ ⟨d₂, hd₂, h2⟩
    refine ⟨d₁ * d₂, (dis S).mul_mem hd₁ hd₂, fun z ↦ ?_⟩
    change (d₁.1 (d₂.1 z)).1.val = _
    rw [h1 (d₂.1 z), h2 z, map_add]
    abel
  · rintro w _ ⟨d, hd, h1⟩
    refine ⟨d⁻¹, (dis S).inv_mem hd, fun z ↦ ?_⟩
    have hact : d.1 (d⁻¹.1 z) = z := by
      change (d * d⁻¹).1 z = z; rw [mul_inv_cancel]; rfl
    have h2 := h1 (d⁻¹.1 z)
    rw [hact] at h2
    rw [map_neg, h2]
    abel

private lemma affine_subalgebra_closure_invariant {A : Type u} [AddCommGroup A] {f : A ≃+ A}
    {S : Subalgebra (AffineLQ A (oneSubEnd f) f 0)}
    (h0 : (⟨0⟩ : AffineLQ A (oneSubEnd f) f 0) ∈ S) :
    let N := AddSubgroup.closure {v : A | (⟨v⟩ : AffineLQ A (oneSubEnd f) f 0) ∈ S}
    N.map (oneSubEnd f) ≤ N ∧ N.map f.toAddMonoidHom = N := by
  intro N
  have hf_mem : N ≤ N.comap f.toAddMonoidHom := by
    rw [AddSubgroup.closure_le]
    intro v hv
    have hm : (⟨0⟩ : AffineLQ A (oneSubEnd f) f 0) * ⟨v⟩ ∈ S := S.mul_mem h0 hv
    have hval : (⟨0⟩ * ⟨v⟩ : AffineLQ A (oneSubEnd f) f 0) = ⟨f v⟩ := by
      ext; simp [AffineLQ.val_mul]
    rw [hval] at hm
    exact AddSubgroup.subset_closure hm
  have hfs_mem : N ≤ N.comap f.symm.toAddMonoidHom := by
    rw [AddSubgroup.closure_le]
    intro v hv
    have hl : LeftQuasigroup.ldiv (⟨0⟩ : AffineLQ A (oneSubEnd f) f 0) ⟨v⟩ ∈ S :=
      S.ldiv_mem h0 hv
    have hval : LeftQuasigroup.ldiv (⟨0⟩ : AffineLQ A (oneSubEnd f) f 0) ⟨v⟩ = ⟨f.symm v⟩ := by
      ext; simp [AffineLQ.val_ldiv]
    rw [hval] at hl
    exact AddSubgroup.subset_closure hl
  have hfN : N.map f.toAddMonoidHom = N := (CentralExt.fiberCon_map_eq_iff N).mpr fun a ↦
    ⟨fun ha ↦ hf_mem ha, fun hfa ↦ by simpa using hfs_mem hfa⟩
  have hgN : N.map (oneSubEnd f) ≤ N := by
    rintro _ ⟨v, hv, rfl⟩
    exact N.sub_mem hv (hf_mem hv)
  exact ⟨hgN, hfN⟩

/-- Sharp repair of `Lemma \ref{CDSg for affine}` (`Galois_3.tex:1270-1272`): if an idempotent
central extension `E = CentralExt Q A (oneSubEnd f) f θ` over a nonempty base `Q` is sharp,
then its fiber `AffineLQ A (oneSubEnd f) f 0` is superconnected. -/
theorem isSuperconnected_affineLQ_of_isSharp {Q : Type u} {A : Type v}
    [LeftQuasigroup Q] [Nonempty Q] [AddCommGroup A] {f : A ≃+ A} {θ : Q → Q → A}
    (hid : Quasigroup.IsIdempotent (CentralExt Q A (oneSubEnd f) f θ))
    (hsharp : IsSharp (CentralExt Q A (oneSubEnd f) f θ)) :
    IsSuperconnected (AffineLQ A (oneSubEnd f) f 0) := by
  let Q' := AffineLQ A (oneSubEnd f) f 0
  obtain ⟨hidQ, _, hθ⟩ := CentralExt.isIdempotent_iff.mp hid
  have hzero : ∀ M' : Subalgebra Q', (⟨0⟩ : Q') ∈ M' → IsConnected M' := by
    intro M' h0M
    let N : AddSubgroup A := AddSubgroup.closure {v : A | (⟨v⟩ : Q') ∈ M'}
    obtain ⟨hgN, hfN⟩ := affine_subalgebra_closure_invariant h0M
    have hf_iff := (CentralExt.fiberCon_map_eq_iff N).mp hfN
    let N_sub : Subalgebra Q' :=
      { carrier := {z : Q' | z.val ∈ N}
        mul_mem' := fun {u w} hu hw ↦ by
          change (u * w).val ∈ N
          rw [AffineLQ.val_mul, add_zero]
          exact N.add_mem (hgN ⟨u.val, hu, rfl⟩) ((hf_iff w.val).mp hw)
        ldiv_mem' := fun {u w} hu hw ↦ by
          change (LeftQuasigroup.ldiv u w).val ∈ N
          rw [AffineLQ.val_ldiv, sub_zero]
          exact (hf_iff _).mpr (by
            rw [AddEquiv.apply_symm_apply]
            exact N.sub_mem hw (hgN ⟨u.val, hu, rfl⟩)) }
    have h0N : (⟨0⟩ : Q') ∈ N_sub := N.zero_mem
    let α := CentralExt.fiberCon (Q := Q) (A := A) (g := oneSubEnd f) (f := f) (θ := θ) N hgN hfN
    have horb : α = orbitCongruence (disRelCon α) :=
      (isSharp_iff_orbit_disRel_and_disUpper.mp hsharp α).1.symm
    let x₀ : Q := Classical.arbitrary Q
    have hθx : θ x₀ x₀ ∈ N := by rw [hθ x₀]; exact N.zero_mem
    have hSN : IsConnectedBy
        (Subalgebra.ofIdempotentClass (CentralExt.fiberCon_idempotentClass N hgN hfN hidQ hθx))
        (dis (Subalgebra.ofIdempotentClass
          (CentralExt.fiberCon_idempotentClass N hgN hfN hidQ hθx))) :=
      CentralExt.isConnectedBy_dis_fiber_of_orbitCongruence_disRel_fiberCon_eq
        hgN hfN hidQ horb x₀ hθx
    let S_N := Subalgebra.ofIdempotentClass
      (CentralExt.fiberCon_idempotentClass (θ := θ) N hgN hfN hidQ hθx)
    have hp_fst : ∀ p : S_N, p.1.fst = x₀ ∧ p.1.snd ∈ N := fun ⟨p, hp⟩ ↦ by
      have hp' : α ⟨x₀, 0⟩ p := hp
      rw [CentralExt.fiberCon_rel] at hp'
      exact ⟨hp'.1.symm, by simpa using N.neg_mem hp'.2⟩
    let eS : S_N ≃* N_sub :=
      { toFun := fun p ↦ ⟨⟨p.1.snd⟩, (hp_fst p).2⟩
        invFun := fun z ↦ ⟨⟨x₀, z.1.val⟩, by
          change α ⟨x₀, 0⟩ ⟨x₀, z.1.val⟩
          rw [CentralExt.fiberCon_rel]
          exact ⟨rfl, by simpa using N.neg_mem z.2⟩⟩
        left_inv := fun p ↦ Subtype.ext (CentralExt.ext (hp_fst p).1.symm rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_mul' := fun p q ↦ by
          have hp1 : p.1.fst = x₀ := (hp_fst p).1
          have hq1 : q.1.fst = x₀ := (hp_fst q).1
          have hval : (oneSubEnd f) p.1.snd + f q.1.snd + θ p.1.fst q.1.fst =
              oneSubEnd f p.1.snd + f q.1.snd + 0 := by
            rw [hp1, hq1, hθ x₀]
          exact Subtype.ext (AffineLQ.ext hval) }
    have hNconn : IsConnectedBy N_sub (dis N_sub) := isConnectedBy_dis_of_mulEquiv eS hSN
    have hM_le_N : ∀ z : M', z.1 ∈ N_sub := fun z ↦ AddSubgroup.subset_closure z.2
    rw [isConnected_iff]
    intro p q
    let pN : N_sub := ⟨p.1, hM_le_N p⟩
    let qN : N_sub := ⟨q.1, hM_le_N q⟩
    obtain ⟨d, hd, hpq⟩ := (isConnectedBy_iff.mp hNconn) pN qN
    obtain ⟨u, hu, hshift⟩ := affine_dis_shift_mem_map N_sub N (fun s ↦ s.2) hfN hd
    obtain ⟨d', _, hshift'⟩ := affine_exists_dis_shift_of_mem_closure h0M hu
    refine ⟨d', Subtype.ext (AffineLQ.ext ?_)⟩
    have h1 : (d.1 qN).1.val = q.1.val + oneSubEnd f u := hshift qN
    have h2 : (d'.1 q).1.val = q.1.val + oneSubEnd f u := hshift' q
    have h3 : p.1.val = (d.1 qN).1.val := congrArg (fun x : N_sub ↦ x.1.val) hpq
    rw [h3, h1, h2]
  intro M
  by_cases hne : Nonempty M
  · obtain ⟨a⟩ := hne
    let t := affineTranslateEquiv f (-a.1.val)
    let M' := M.map t.toMulHom
    have h0M : (⟨0⟩ : Q') ∈ M' := ⟨a.1, a.2, by ext; simp [t, affineTranslateEquiv]⟩
    let eM : M ≃* M' :=
      { toFun := fun x ↦ ⟨t x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨t.symm y.1, by
          rcases y.2 with ⟨x, hx, heq⟩
          change t x = y.1 at heq
          rw [← heq, t.symm_apply_apply]
          exact hx⟩
        left_inv := fun x ↦ Subtype.ext (t.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (t.apply_symm_apply y.1)
        map_mul' := fun x y ↦ Subtype.ext (t.map_mul x.1 y.1) }
    exact isConnected_of_surjective eM.symm.toMulHom eM.symm.surjective (hzero M' h0M)
  · rw [isConnected_iff]
    intro a
    exact False.elim (hne ⟨a⟩)

/-- Special affine case of `isSuperconnected_affineLQ_of_isSharp`: any sharp affine quandle
`AffineLQ A (oneSubEnd f) f 0` is superconnected (`Galois_3.tex:1287`). -/
theorem isSuperconnected_affineLQ_of_isSharp' {A : Type v} [AddCommGroup A] {f : A ≃+ A}
    (hsharp : IsSharp (AffineLQ A (oneSubEnd f) f 0)) :
    IsSuperconnected (AffineLQ A (oneSubEnd f) f 0) := by
  let e : CentralExt PUnit.{1} A (oneSubEnd f) f (fun _ _ ↦ 0) ≃*
      AffineLQ A (oneSubEnd f) f 0 :=
    CentralExt.subsingletonEquivAffineLQ (Q := PUnit.{1}) (g := oneSubEnd f) (f := f)
      (fun _ _ ↦ (0 : A))
  have hidE : Quasigroup.IsIdempotent (CentralExt PUnit.{1} A (oneSubEnd f) f (fun _ _ ↦ 0)) :=
    CentralExt.isIdempotent_of (fun _ ↦ rfl) (fun a ↦ by simp) (fun _ ↦ rfl)
  exact isSuperconnected_affineLQ_of_isSharp hidE (isSharp_of_mulEquiv e.symm hsharp)

end AffineFiberSuperconnected

/-! ### Reconstruction (`[CP, 7.9]`), Extension (`[Super, 1.12]`), and Latin (`[Super, 2.15]`) -/

section ReconstructionAndExtension

private lemma rack_conj_leftMulGen {Q : Type*} [LeftQuasigroup Q] (hr : IsRack Q)
    (k : lmlt Q) (z : Q) : k * leftMulGen z * k⁻¹ = leftMulGen (k.1 z) := by
  induction k using lmlt_induction generalizing z with
  | hgen u =>
    ext w
    change u * (z * LeftQuasigroup.ldiv u w) = (u * z) * w
    rw [hr u z (LeftQuasigroup.ldiv u w), LeftQuasigroup.mul_ldiv_cancel]
  | hone => simp
  | hmul a b iha ihb =>
    calc (a * b) * leftMulGen z * (a * b)⁻¹
        = a * (b * leftMulGen z * b⁻¹) * a⁻¹ := by group
      _ = a * leftMulGen (b.1 z) * a⁻¹ := by rw [ihb z]
      _ = leftMulGen (a.1 (b.1 z)) := iha (b.1 z)
  | hinv a iha =>
    have h := iha (a⁻¹.1 z)
    rw [show a.1 (a⁻¹.1 z) = (a * a⁻¹).1 z from rfl, mul_inv_cancel, Subgroup.coe_one,
      Equiv.Perm.coe_one, id_eq] at h
    calc a⁻¹ * leftMulGen z * (a⁻¹)⁻¹
        = a⁻¹ * (a * leftMulGen (a⁻¹.1 z) * a⁻¹) * a := by rw [h]; simp
      _ = leftMulGen (a⁻¹.1 z) := by group

/-- Elementary direct proof of `[CP, Proposition 7.9]`: a semiregular quandle `Q` with a
congruence `α ≤ centerCon Q` satisfying `α = O_{Dis_α}` is isomorphic to a central extension
over `Quot α` with `proj₁ ∘ e = quotMk α` and `θ q q = 0`. -/
theorem centralExt_of_semiregular_quandle {Q : Type u} [LeftQuasigroup Q]
    (hq : IsQuandle Q) [Nonempty Q] (hreg : IsSemiregular Q) {α : Con Q}
    (hcent : α ≤ centerCon Q) (horb : α = orbitCongruence (disRelCon α)) :
    ∃ (A : Type u) (_ : AddCommGroup A) (f : A ≃+ A) (θ : Quot α → Quot α → A)
      (e : Q ≃* CentralExt (Quot α) A (oneSubEnd f) f θ),
      CentralExt.proj₁.comp e.toMulHom = quotMk α ∧ ∀ q : Quot α, θ q q = 0 := by
  let H : Subgroup (dis Q) := (disRel α).subgroupOf (dis Q)
  let instComm : CommGroup H :=
    { (inferInstance : Group H) with
      mul_comm := fun a b ↦ Subtype.ext (Subtype.ext
        (disRel_central_in_dis_of_le_centerCon hcent a.1.1 a.2 b.1.1 b.1.2)) }
  let A := Additive H
  let instAdd : AddCommGroup A := @Additive.addCommGroup H instComm
  let x₀ : Q := Classical.arbitrary Q
  let mkA : ∀ {g : lmlt Q}, g ∈ disRel α → A := fun {g} hg ↦
    Additive.ofMul ⟨⟨g, disRel_le_dis α hg⟩, hg⟩
  let valA : A → lmlt Q := fun a ↦ (Additive.toMul a).1.1
  have valA_mem : ∀ a : A, valA a ∈ disRel α := fun a ↦ (Additive.toMul a).2
  have valA_mkA : ∀ {g : lmlt Q} (hg : g ∈ disRel α), valA (mkA hg) = g := fun _ ↦ rfl
  have valA_zero : valA (0 : A) = 1 := rfl
  have valA_add : ∀ a b : A, valA (a + b) = valA a * valA b := fun _ _ ↦ rfl
  have valA_neg : ∀ a : A, valA (-a) = (valA a)⁻¹ := fun _ ↦ rfl
  have valA_inj : Function.Injective valA := fun _ _ h ↦
    Additive.toMul.injective (Subtype.ext (Subtype.ext h))
  let f : A ≃+ A :=
    { toFun := fun a ↦ mkA ((disRel_normal α).conj_mem (valA a) (valA_mem a) (leftMulGen x₀))
      invFun := fun a ↦ mkA (by
        simpa only [inv_inv] using
          (disRel_normal α).conj_mem (valA a) (valA_mem a) (leftMulGen x₀)⁻¹)
      left_inv := fun a ↦ valA_inj (by rw [valA_mkA, valA_mkA]; group)
      right_inv := fun a ↦ valA_inj (by rw [valA_mkA, valA_mkA]; group)
      map_add' := fun a b ↦ valA_inj (by
        change leftMulGen x₀ * valA (a + b) * (leftMulGen x₀)⁻¹ =
          (leftMulGen x₀ * valA a * (leftMulGen x₀)⁻¹) *
            (leftMulGen x₀ * valA b * (leftMulGen x₀)⁻¹)
        rw [valA_add]; group) }
  have valA_f : ∀ a : A, valA (f a) = leftMulGen x₀ * valA a * (leftMulGen x₀)⁻¹ := fun _ ↦ rfl
  let s : Quot α → Q := fun q ↦ Classical.choose (quotMk_surjective α q)
  have hs : ∀ q : Quot α, quotMk α (s q) = q := fun q ↦
    Classical.choose_spec (quotMk_surjective α q)
  have hrep : ∀ x : Q, ∃! a : A, (valA a).1 (s (quotMk α x)) = x := by
    intro x
    have hα : α x (s (quotMk α x)) := quotMk_eq_iff.mp ((hs (quotMk α x)).symm)
    have horb' : orbitCongruence (disRelCon α) x (s (quotMk α x)) := horb ▸ hα
    rw [orbitCongruence_rel] at horb'
    obtain ⟨g, hg, hgx⟩ := horb'
    refine ⟨mkA hg, hgx.symm, fun a ha ↦ valA_inj ?_⟩
    have hfix : (g⁻¹ * valA a).1 (s (quotMk α x)) = s (quotMk α x) := by
      calc (g⁻¹ * valA a).1 (s (quotMk α x))
          = g⁻¹.1 ((valA a).1 (s (quotMk α x))) := rfl
        _ = g⁻¹.1 x := congrArg g⁻¹.1 ha
        _ = g⁻¹.1 (g.1 (s (quotMk α x))) := congrArg g⁻¹.1 hgx
        _ = (g⁻¹ * g).1 (s (quotMk α x)) := rfl
        _ = s (quotMk α x) := by rw [inv_mul_cancel]; rfl
    have h1 := isSemiregular_iff.mp hreg (s (quotMk α x)) (g⁻¹ * valA a)
      ((dis Q).mul_mem ((dis Q).inv_mem (disRel_le_dis α hg)) (disRel_le_dis α (valA_mem a))) hfix
    exact (by simpa using congrArg (g * ·) h1 : valA a = g)
  let θ : Quot α → Quot α → A := fun p q ↦ Classical.choose (hrep (s p * s q)).exists
  have hθ_spec : ∀ p q : Quot α, (valA (θ p q)).1 (s (p * q)) = s p * s q := fun p q ↦ by
    have hq_mul : quotMk α (s p * s q) = p * q := (quotMk_mul α (s p) (s q)).symm.trans (by
      rw [hs, hs])
    have h := Classical.choose_spec (hrep (s p * s q)).exists
    exact (congrArg (fun r ↦ (valA (θ p q)).1 (s r)) hq_mul.symm).trans h
  have hθ_diag : ∀ q : Quot α, θ q q = 0 := fun q ↦ by
    have hq_idem : s q * s q = s q := hq.2 (s q)
    have h0 : (valA (0 : A)).1 (s (quotMk α (s q * s q))) = s q * s q := by
      rw [hq_idem, hs q, valA_zero]
      rfl
    exact ExistsUnique.unique (hrep (s q * s q))
      (Classical.choose_spec (hrep (s q * s q)).exists) h0
  have hconj_s : ∀ (p : Quot α) (a : A),
      leftMulGen (s p) * valA a * (leftMulGen (s p))⁻¹ = valA (f a) := fun p a ↦ by
    let d := leftMulGen (s p) * (leftMulGen x₀)⁻¹
    have hd : d ∈ dis Q := leftMulGen_mul_inv_mem_disRel trivial
    have hsp : leftMulGen (s p) = d * leftMulGen x₀ := by dsimp only [d]; group
    have hcomm := disRel_central_in_dis_of_le_centerCon hcent (valA (f a)) (valA_mem (f a)) d hd
    rw [hsp, valA_f]
    calc (d * leftMulGen x₀) * valA a * (d * leftMulGen x₀)⁻¹
        = d * (leftMulGen x₀ * valA a * (leftMulGen x₀)⁻¹) * d⁻¹ := by group
      _ = d * valA (f a) * d⁻¹ := rfl
      _ = valA (f a) * d * d⁻¹ := by rw [← hcomm]
      _ = valA (f a) := by group
  let eInvFun : CentralExt (Quot α) A (oneSubEnd f) f θ → Q := fun z ↦ (valA z.snd).1 (s z.fst)
  have heInv_mul : ∀ z₁ z₂ : CentralExt (Quot α) A (oneSubEnd f) f θ,
      eInvFun (z₁ * z₂) = eInvFun z₁ * eInvFun z₂ := by
    rintro ⟨p, a⟩ ⟨q, b⟩
    change (valA (oneSubEnd f a + f b + θ p q)).1 (s (p * q)) =
      (valA a).1 (s p) * (valA b).1 (s q)
    have hrhs : (valA a).1 (s p) * (valA b).1 (s q) =
        (leftMulGen ((valA a).1 (s p)) * valA b).1 (s q) := rfl
    have hconj_a : leftMulGen (s p) * (valA a)⁻¹ * (leftMulGen (s p))⁻¹ = (valA (f a))⁻¹ := by
      have := hconj_s p (-a)
      rwa [valA_neg, map_neg, valA_neg] at this
    have hconj_eq : valA a * leftMulGen (s p) * (valA a)⁻¹ * valA b =
        (valA a * (valA (f a))⁻¹) * valA (f b) * leftMulGen (s p) := by
      calc valA a * leftMulGen (s p) * (valA a)⁻¹ * valA b
          = valA a * (leftMulGen (s p) * (valA a)⁻¹ * (leftMulGen (s p))⁻¹) *
              (leftMulGen (s p) * valA b * (leftMulGen (s p))⁻¹) * leftMulGen (s p) := by group
        _ = (valA a * (valA (f a))⁻¹) * valA (f b) * leftMulGen (s p) := by
            rw [hconj_a, hconj_s p b, mul_assoc, mul_assoc]
    have hact_s : (leftMulGen (s p)).1 (s q) = (valA (θ p q)).1 (s (p * q)) := by
      change s p * s q = _; exact (hθ_spec p q).symm
    have hval_lhs : valA (oneSubEnd f a + f b + θ p q) =
        (valA a * (valA (f a))⁻¹) * valA (f b) * valA (θ p q) := by
      rw [valA_add, valA_add, AffineLQ.oneSubEnd_apply, sub_eq_add_neg, valA_add, valA_neg]
    rw [hrhs, ← rack_conj_leftMulGen hq.1 (valA a) (s p), hconj_eq, hval_lhs]
    exact congrArg ((valA a * (valA (f a))⁻¹ * valA (f b)).1) hact_s.symm
  let eInvHom : CentralExt (Quot α) A (oneSubEnd f) f θ →ₙ* Q :=
    ⟨eInvFun, heInv_mul⟩
  have heInv_bij : Function.Bijective eInvHom := by
    refine ⟨fun z₁ z₂ hz ↦ ?_, fun x ↦ ?_⟩
    · have hp₁ : quotMk α (eInvFun z₁) = z₁.fst := by
        have hrel : α ((valA z₁.snd).1 (s z₁.fst)) (s z₁.fst) :=
          (disRel_le_disUpper α (valA_mem z₁.snd)).2 (s z₁.fst)
        exact (quotMk_eq_iff.mpr hrel).trans (hs z₁.fst)
      have hp₂ : quotMk α (eInvFun z₂) = z₂.fst := by
        have hrel : α ((valA z₂.snd).1 (s z₂.fst)) (s z₂.fst) :=
          (disRel_le_disUpper α (valA_mem z₂.snd)).2 (s z₂.fst)
        exact (quotMk_eq_iff.mpr hrel).trans (hs z₂.fst)
      have hfst : z₁.fst = z₂.fst := by rw [← hp₁, ← hp₂]; exact congrArg (quotMk α) hz
      have hsnd : z₁.snd = z₂.snd := by
        have hz' : (valA z₁.snd).1 (s z₁.fst) = (valA z₂.snd).1 (s z₁.fst) := by
          have hz12 : (valA z₁.snd).1 (s z₁.fst) = (valA z₂.snd).1 (s z₂.fst) := hz
          rwa [← hfst] at hz12
        have hfix : ((valA z₂.snd)⁻¹ * valA z₁.snd).1 (s z₁.fst) = s z₁.fst := by
          change (valA z₂.snd)⁻¹.1 ((valA z₁.snd).1 (s z₁.fst)) = s z₁.fst
          rw [hz']
          change ((valA z₂.snd)⁻¹ * valA z₂.snd).1 (s z₁.fst) = _
          rw [inv_mul_cancel]; rfl
        have h1 := isSemiregular_iff.mp hreg (s z₁.fst) ((valA z₂.snd)⁻¹ * valA z₁.snd)
          ((dis Q).mul_mem ((dis Q).inv_mem (disRel_le_dis α (valA_mem z₂.snd)))
            (disRel_le_dis α (valA_mem z₁.snd))) hfix
        exact valA_inj (by simpa using congrArg (valA z₂.snd * ·) h1)
      exact CentralExt.ext hfst hsnd
    · obtain ⟨a, ha, _⟩ := hrep x
      exact ⟨⟨quotMk α x, a⟩, ha⟩
  let e : Q ≃* CentralExt (Quot α) A (oneSubEnd f) f θ :=
    (MulEquiv.ofBijective eInvHom heInv_bij).symm
  refine ⟨A, instAdd, f, θ, e, ?_, hθ_diag⟩
  ext x
  have hx : eInvFun (e x) = x := (MulEquiv.ofBijective eInvHom heInv_bij).apply_symm_apply x
  have hrel : α ((valA (e x).snd).1 (s (e x).fst)) (s (e x).fst) :=
    (disRel_le_disUpper α (valA_mem (e x).snd)).2 (s (e x).fst)
  change (e x).fst = quotMk α x
  conv_rhs => rw [← hx]
  exact ((hs (e x).fst).symm).trans (quotMk_eq_iff.mpr (α.symm hrel))

end ReconstructionAndExtension

section ExtensionAndLatin

private lemma lmlt_lift_quot_subalgebra {Q : Type*} [LeftQuasigroup Q] (α : Con Q)
    (S : Subalgebra Q) (h : lmlt (S.map (quotMk α))) :
    ∃ g : lmlt S, ∀ z : S,
      (⟨quotMk α (g.1 z).1, ⟨(g.1 z).1, (g.1 z).2, rfl⟩⟩ : S.map (quotMk α)) =
        h.1 ⟨quotMk α z.1, ⟨z.1, z.2, rfl⟩⟩ := by
  let Sbar := S.map (quotMk α)
  let mkBar : S → Sbar := fun z ↦ ⟨quotMk α z.1, ⟨z.1, z.2, rfl⟩⟩
  induction h using lmlt_induction with
  | hgen q =>
    rcases q.2 with ⟨x, hx, hxq⟩
    refine ⟨leftMulGen ⟨x, hx⟩, fun z ↦ Subtype.ext ?_⟩
    change quotMk α (x * z.1) = q.1 * quotMk α z.1
    rw [← hxq, quotMk_mul]
  | hone => exact ⟨1, fun _ ↦ rfl⟩
  | hmul a b iha ihb =>
    obtain ⟨ga, hga⟩ := iha; obtain ⟨gb, hgb⟩ := ihb
    refine ⟨ga * gb, fun z ↦ ?_⟩
    change mkBar (ga.1 (gb.1 z)) = a.1 (b.1 (mkBar z))
    exact (hga (gb.1 z)).trans (congrArg a.1 (hgb z))
  | hinv a iha =>
    obtain ⟨ga, hga⟩ := iha
    refine ⟨ga⁻¹, fun z ↦ ?_⟩
    apply a.1.injective
    have h1 : a.1 (mkBar (ga⁻¹.1 z)) = mkBar (ga.1 (ga⁻¹.1 z)) := (hga (ga⁻¹.1 z)).symm
    have h2 : ga.1 (ga⁻¹.1 z) = z := by
      change (ga * ga⁻¹).1 z = z; rw [mul_inv_cancel]; rfl
    have h3 : a.1 (a⁻¹.1 (mkBar z)) = mkBar z := by
      change (a * a⁻¹).1 (mkBar z) = mkBar z; rw [mul_inv_cancel]; rfl
    rw [h1, h2, h3]

private lemma lmlt_lift_inter_subalgebra {Q : Type*} [LeftQuasigroup Q] {S B : Subalgebra Q}
    (T : Subalgebra B) (hTB : ∀ z : T, z.1.1 ∈ S) (k : lmlt T) :
    ∃ g : lmlt S, ∀ z : T, (g.1 ⟨z.1.1, hTB z⟩).1 = (k.1 z).1.1 := by
  induction k using lmlt_induction with
  | hgen w => exact ⟨leftMulGen ⟨w.1.1, hTB w⟩, fun _ ↦ rfl⟩
  | hone => exact ⟨1, fun _ ↦ rfl⟩
  | hmul a b iha ihb =>
    obtain ⟨ga, hga⟩ := iha; obtain ⟨gb, hgb⟩ := ihb
    refine ⟨ga * gb, fun z ↦ ?_⟩
    change (ga.1 (gb.1 ⟨z.1.1, hTB z⟩)).1 = _
    rw [show gb.1 ⟨z.1.1, hTB z⟩ = ⟨(b.1 z).1.1, hTB (b.1 z)⟩ from Subtype.ext (hgb z),
      hga (b.1 z)]
    rfl
  | hinv a iha =>
    obtain ⟨ga, hga⟩ := iha
    refine ⟨ga⁻¹, fun z ↦ ?_⟩
    let w := a⁻¹.1 z
    have hwa : a.1 w = z := by
      change (a * a⁻¹).1 z = z; rw [mul_inv_cancel]; rfl
    have hga_w := hga w
    rw [hwa] at hga_w
    have hsub : ga.1 ⟨w.1.1, hTB w⟩ = ⟨z.1.1, hTB z⟩ := Subtype.ext hga_w
    have hinv : ga⁻¹.1 ⟨z.1.1, hTB z⟩ = ⟨w.1.1, hTB w⟩ := by
      rw [← hsub]; change (ga⁻¹ * ga).1 ⟨w.1.1, hTB w⟩ = _; rw [inv_mul_cancel]; rfl
    exact congrArg Subtype.val hinv

/-- Elementary direct proof of `[Super, Corollary 1.12]`: if `Q` is idempotent, `Quot α` is
superconnected, and every congruence block `[x]_α` is superconnected, then `Q` is
superconnected (`Galois_3.tex:1315-1316`). -/
theorem isSuperconnected_of_quot_of_blocks {Q : Type*} [LeftQuasigroup Q]
    (hid : Quasigroup.IsIdempotent Q) (α : Con Q) (hquot : IsSuperconnected (Quot α))
    (hblocks : ∀ x : Q,
      IsSuperconnected (Subalgebra.ofIdempotentClass (quotMk_mul_self_of_isIdempotent hid α x))) :
    IsSuperconnected Q := by
  intro S
  rw [isConnected_iff]
  intro a b
  let Sbar := S.map (quotMk α)
  have ha_bar : quotMk α a.1 ∈ Sbar := ⟨a.1, a.2, rfl⟩
  have hb_bar : quotMk α b.1 ∈ Sbar := ⟨b.1, b.2, rfl⟩
  obtain ⟨h, hh⟩ := (isConnected_iff.mp (hquot Sbar)) ⟨quotMk α a.1, ha_bar⟩ ⟨quotMk α b.1, hb_bar⟩
  obtain ⟨g₁, hg₁⟩ := lmlt_lift_quot_subalgebra α S h
  have hrel : α (g₁.1 b).1 a.1 := by
    have h1 := congrArg Subtype.val (hg₁ b)
    have h2 := congrArg Subtype.val hh
    dsimp only at h1 h2
    exact quotMk_eq_iff.mp (h1.trans h2.symm)
  let B := Subalgebra.ofIdempotentClass (quotMk_mul_self_of_isIdempotent hid α a.1)
  let T : Subalgebra B :=
    { carrier := {z : B | z.1 ∈ S}
      mul_mem' := fun {x y} hx hy ↦ S.mul_mem hx hy
      ldiv_mem' := fun {x y} hx hy ↦ S.ldiv_mem hx hy }
  have haT : (⟨a.1, α.refl a.1⟩ : B) ∈ T := a.2
  have hb'T : (⟨(g₁.1 b).1, α.symm hrel⟩ : B) ∈ T := (g₁.1 b).2
  obtain ⟨k, hk⟩ := (isConnected_iff.mp (hblocks a.1 T))
    ⟨⟨a.1, α.refl a.1⟩, haT⟩ ⟨⟨(g₁.1 b).1, α.symm hrel⟩, hb'T⟩
  obtain ⟨g₂, hg₂⟩ := lmlt_lift_inter_subalgebra T (fun z ↦ z.2) k
  refine ⟨g₂ * g₁, Subtype.ext ?_⟩
  change a.1 = (g₂.1 (g₁.1 b)).1
  have hb_eq : (g₁.1 b : S) = ⟨(⟨(g₁.1 b).1, α.symm hrel⟩ : B).1, hb'T⟩ := rfl
  rw [hb_eq, hg₂ ⟨⟨(g₁.1 b).1, α.symm hrel⟩, hb'T⟩, ← hk]

/-- Elementary direct proof of `[Super, Theorem 2.15]` in the affine case: if
`AffineLQ A (oneSubEnd f) f 0` is superconnected, then `oneSubEnd f` is bijective and
`AffineLQ A (oneSubEnd f) f 0` is latin (`Galois_3.tex:1317`). -/
theorem isLatin_affineLQ_of_isSuperconnected {A : Type u} [AddCommGroup A] {f : A ≃+ A}
    (hs : IsSuperconnected (AffineLQ A (oneSubEnd f) f 0)) :
    Function.Bijective (oneSubEnd f) ∧ IsLatin (AffineLQ A (oneSubEnd f) f 0) := by
  let Q' := AffineLQ A (oneSubEnd f) f 0
  have hid : Quasigroup.IsIdempotent Q' := AffineLQ.isQuandle_of_one_sub.2
  have hfaith : IsFaithful Q' := hs.isFaithful_of_isIdempotent hid
  have hinj : Function.Injective (oneSubEnd f) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hperm : LeftQuasigroup.leftMulPerm (⟨a⟩ : Q') = LeftQuasigroup.leftMulPerm (⟨0⟩ : Q') := by
      ext y
      simp [AffineLQ.val_mul, ha]
    exact congrArg AffineLQ.val (isFaithful_iff.mp hfaith ⟨a⟩ ⟨0⟩ hperm)
  have hconn : IsConnectedBy Q' (dis Q') :=
    IsIdempotent.isConnectedBy_dis_of_isConnected hid hs.isConnected
  have hsurj : Function.Surjective (oneSubEnd f) := by
    intro b
    let eTop : (⊤ : Subalgebra Q') ≃* Q' :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, Subalgebra.mem_top x⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    have hconnTop : IsConnectedBy (⊤ : Subalgebra Q') (dis (⊤ : Subalgebra Q')) :=
      isConnectedBy_dis_of_mulEquiv eTop.symm hconn
    obtain ⟨dT, hdT, hdTb⟩ :=
      (isConnectedBy_iff.mp hconnTop) ⟨⟨b⟩, Subalgebra.mem_top _⟩ ⟨⟨0⟩, Subalgebra.mem_top _⟩
    have hfT : (⊤ : AddSubgroup A).map f.toAddMonoidHom = ⊤ :=
      (CentralExt.fiberCon_map_eq_iff ⊤).mpr fun _ ↦ Iff.rfl
    obtain ⟨u, _, hshift⟩ :=
      affine_dis_shift_mem_map (⊤ : Subalgebra Q') ⊤ (fun _ ↦ trivial) hfT hdT
    have hval := congrArg (fun z : (⊤ : Subalgebra Q') ↦ z.1.val) hdTb
    rw [hshift ⟨⟨0⟩, Subalgebra.mem_top _⟩, zero_add] at hval
    exact ⟨u, hval.symm⟩
  have hbij : Function.Bijective (oneSubEnd f) := ⟨hinj, hsurj⟩
  refine ⟨hbij, fun y ↦ ?_⟩
  have hcomp : (fun x : Q' ↦ x * y) =
      AffineLQ.mk ∘ (fun a : A ↦ a + f y.val) ∘ (oneSubEnd f) ∘ AffineLQ.val := by
    ext x; simp [Q', AffineLQ.val_mul]
  rw [hcomp]
  have hmk : Function.Bijective (AffineLQ.mk : A → Q') :=
    ⟨fun _ _ h ↦ by cases h; rfl, fun ⟨a⟩ ↦ ⟨a, rfl⟩⟩
  have hval : Function.Bijective (AffineLQ.val : Q' → A) :=
    ⟨fun _ _ h ↦ AffineLQ.ext h, fun a ↦ ⟨⟨a⟩, rfl⟩⟩
  have hadd : Function.Bijective (fun a : A ↦ a + f y.val) :=
    ⟨add_left_injective (f y.val), fun z ↦ ⟨z - f y.val, sub_add_cancel _ _⟩⟩
  exact hmk.comp (hadd.comp (hbij.comp hval))

/-- Elementary direct proof of `[Super, Theorem 2.15]` in the central-extension case: if `Q'`
and the fiber `AffineLQ A g f 0` are latin, then `CentralExt Q' A g f θ` is latin. -/
theorem isLatin_centralExt_of_isLatin_of_isLatin_fiber {Q' : Type u} {A : Type v}
    [LeftQuasigroup Q'] [AddCommGroup A] {g : AddMonoid.End A} {f : A ≃+ A} {θ : Q' → Q' → A}
    (hQ' : IsLatin Q') (hA : IsLatin (AffineLQ A g f 0)) :
    IsLatin (CentralExt Q' A g f θ) := by
  intro ⟨y, b⟩
  refine ⟨fun ⟨x₁, a₁⟩ ⟨x₂, a₂⟩ h ↦ ?_, fun ⟨z, c⟩ ↦ ?_⟩
  · have hfst : x₁ * y = x₂ * y := congrArg CentralExt.fst h
    have hx : x₁ = x₂ := (hQ' y).1 hfst
    subst hx
    have hsnd : g a₁ + f b + θ x₁ y = g a₂ + f b + θ x₁ y := congrArg CentralExt.snd h
    have hg : g a₁ = g a₂ := add_right_cancel (add_right_cancel hsnd)
    have ha_mul : (⟨a₁⟩ : AffineLQ A g f 0) * ⟨0⟩ = ⟨a₂⟩ * ⟨0⟩ := by
      ext; simpa [AffineLQ.val_mul] using hg
    have ha : a₁ = a₂ := congrArg AffineLQ.val ((hA ⟨0⟩).1 ha_mul)
    exact CentralExt.ext rfl ha
  · obtain ⟨x, rfl⟩ := (hQ' y).2 z
    obtain ⟨⟨a⟩, ha⟩ := (hA ⟨0⟩).2 ⟨c - f b - θ x y⟩
    have hga : g a = c - f b - θ x y := by
      simpa [AffineLQ.val_mul] using congrArg AffineLQ.val ha
    refine ⟨⟨x, a⟩, CentralExt.ext rfl ?_⟩
    change g a + f b + θ x y = c
    rw [hga]
    abel

end ExtensionAndLatin

/-! ### `Thm \ref{nilpotent CDSg_0}`: Sound Parts, Sharp Repair, Disproof, and Witness -/

section NilpotentCDSgTheorem

/-- Sound `(ii) → (i)` direction of `Theorem \ref{nilpotent CDSg_0}` (`Galois_3.tex:1327`):
every semiregular superconnected latin quandle has CDSg. -/
theorem hasCDSg_of_isSemiregular_of_isSuperconnected_of_isLatin_of_isQuandle
    {Q : Type*} [LeftQuasigroup Q]
    (h : IsSemiregular Q ∧ IsSuperconnected Q ∧ IsLatin Q ∧ IsQuandle Q) : HasCDSg Q :=
  h.1.hasCDSg_of_isSuperconnected_of_isIdempotent h.2.1 h.2.2.2.2

/-- Sound `(ii) → (i)` direction strengthened with `IsSharp Q`. -/
theorem isSharp_and_hasCDSg_of_isSemiregular_of_isSuperconnected_of_isLatin_of_isQuandle
    {Q : Type*} [LeftQuasigroup Q]
    (h : IsSemiregular Q ∧ IsSuperconnected Q ∧ IsLatin Q ∧ IsQuandle Q) :
    IsSharp Q ∧ HasCDSg Q :=
  ⟨h.2.1.isSharp_of_isIdempotent h.2.2.2.2,
    hasCDSg_of_isSemiregular_of_isSuperconnected_of_isLatin_of_isQuandle h⟩

private lemma nilpotent_idempotent_sharp_cdsg_forward :
    ∀ (n : ℕ) (Q : Type u) [LeftQuasigroup Q],
      IsNilpotentOfLength Q n → Quasigroup.IsIdempotent Q → IsSharp Q → HasCDSg Q →
        IsSemiregular Q ∧ IsSuperconnected Q ∧ IsLatin Q ∧ IsQuandle Q
  | 0, Q, _, hnil, hid, _, _ => by
    have hsub : Subsingleton Q := (isNilpotentOfLength_zero_iff_subsingleton Q).mp hnil
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isSemiregular_iff]
      intro x g _ _
      exact Subtype.ext (Equiv.ext fun y ↦ Subsingleton.elim _ _)
    · intro S
      rw [isConnected_iff]
      intro a b
      exact ⟨1, Subtype.ext (Subsingleton.elim _ _)⟩
    · intro x
      exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun b ↦ ⟨b, Subsingleton.elim _ _⟩⟩
    · exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, hid⟩
  | n + 1, Q, _, hnil, hid, hsharp, hcdsg => by
    rcases isEmpty_or_nonempty Q with hempty | hne
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [isSemiregular_iff]; intro x; exact isEmptyElim x
      · intro S; rw [isConnected_iff]; intro a; exact isEmptyElim a.1
      · intro x; exact isEmptyElim x
      · exact ⟨fun x ↦ isEmptyElim x, hid⟩
    · let α := centerCon Q
      have hnil_q : IsNilpotentOfLength (Quot α) n := isNilpotentOfLength_quot_centerCon hnil
      have hid_q : Quasigroup.IsIdempotent (Quot α) :=
        isIdempotent_of_surjective (quotMk α) (quotMk_surjective α) hid
      have hsharp_q : IsSharp (Quot α) := hsharp.quot α
      have hquot_faith : ∀ β : Con Q, IsFaithful (Quot β) :=
        hcdsg.all_quot_isFaithful_of_isSharp hsharp
      have hquot_faith_q : ∀ η : Con (Quot α), IsFaithful (Quot η) :=
        all_quot_isFaithful_of_surjective (quotMk α) (quotMk_surjective α) hquot_faith
      have hcdo : HasCDOs Q := hcdsg.hasCDOs_of_isSharp hsharp
      have hcdo_q : HasCDOs (Quot α) := hcdo.quot α
      have hiff_q : (IsSharp (Quot α) ∧ HasCDOs (Quot α) ∧
            ∀ η : Con (Quot α), IsFaithful (Quot η)) ↔
          (HasCDSg (Quot α) ∧ ∀ η : Con (Quot α), IsFaithful (Quot η)) :=
        (cdsg_vs_cdos_sharp_repair_tfae (Quot α)).out 2 1
      have hcdsg_q : HasCDSg (Quot α) :=
        (hiff_q.mp ⟨hsharp_q, hcdo_q, hquot_faith_q⟩).1
      obtain ⟨hreg_q, hs_q, hlat_q, _⟩ :=
        nilpotent_idempotent_sharp_cdsg_forward n (Quot α) hnil_q hid_q hsharp_q hcdsg_q
      have hdis_eq : disRelCon α = disUpperCon α := by
        have hsh := (isSharp_iff_orbit_disRel_and_disUpper.mp hsharp α)
        rw [← hcdo.2 (disRelCon α), ← hcdo.2 (disUpperCon α), hsh.1, hsh.2]
      have hconn : IsConnectedBy Q (dis Q) := hcdo.isConnectedBy_dis
      have hreg : IsSemiregular Q := by
        rw [isSemiregular_iff]
        intro x g hg hgx
        have hg_map : disMap α ⟨g, hg⟩ = 1 := by
          refine Subtype.ext (isSemiregular_iff.mp hreg_q (quotMk α x) (disMap α ⟨g, hg⟩).1
            (disMap α ⟨g, hg⟩).2 ?_)
          change quotMk α (g.1 x) = quotMk α x
          rw [hgx]
        have hg_upper : g ∈ disUpper α.toSetoid := (disMap_eq_one_iff α).mp hg_map
        have hg_rel : g ∈ disRel α := by
          change g ∈ disRelCon α
          rw [hdis_eq]
          exact hg_upper
        ext y
        obtain ⟨k, hk, rfl⟩ := (isConnectedBy_iff.mp hconn) y x
        have hcomm := disRel_central_in_dis_of_le_centerCon le_rfl g hg_rel k hk
        change g.1 (k.1 x) = k.1 x
        have heq : (g * k).1 x = (k * g).1 x := congrArg (fun u : lmlt Q ↦ u.1 x) hcomm
        change g.1 (k.1 x) = k.1 (g.1 x) at heq
        rw [hgx] at heq
        exact heq
      have hq : IsQuandle Q := hreg.isQuandle_of_isIdempotent hid
      have horb : α = orbitCongruence (disRelCon α) :=
        (isSharp_iff_orbit_disRel_and_disUpper.mp hsharp α).1.symm
      obtain ⟨A, _, f, θ, e, he_proj, hθ_diag⟩ :=
        centralExt_of_semiregular_quandle hq hreg le_rfl horb
      let E := CentralExt (Quot α) A (oneSubEnd f) f θ
      have hid_E : Quasigroup.IsIdempotent E :=
        isIdempotent_of_surjective e.toMulHom e.surjective hid
      have hsharp_E : IsSharp E := isSharp_of_mulEquiv e hsharp
      have hs_fib : IsSuperconnected (AffineLQ A (oneSubEnd f) f 0) :=
        isSuperconnected_affineLQ_of_isSharp hid_E hsharp_E
      have hblocks : ∀ x : Q,
          IsSuperconnected
            (Subalgebra.ofIdempotentClass (quotMk_mul_self_of_isIdempotent hid α x)) := by
        intro x
        let B := Subalgebra.ofIdempotentClass (quotMk_mul_self_of_isIdempotent hid α x)
        have hf_proj : ∀ y : Q, (e y).fst = quotMk α y := fun y ↦
          DFunLike.congr_fun he_proj y
        have hB_fst : ∀ y : B, (e y.1).fst = quotMk α x := fun y ↦
          (hf_proj y.1).trans (quotMk_eq_iff.mpr (α.symm y.2))
        let eB : B ≃* AffineLQ A (oneSubEnd f) f 0 :=
          { toFun := fun y ↦ ⟨(e y.1).snd⟩
            invFun := fun a ↦ ⟨e.symm ⟨quotMk α x, a.val⟩, by
              change α x (e.symm ⟨quotMk α x, a.val⟩)
              rw [← quotMk_eq_iff, ← hf_proj (e.symm ⟨quotMk α x, a.val⟩), e.apply_symm_apply]⟩
            left_inv := fun y ↦ Subtype.ext (e.symm_apply_eq.mpr
              (CentralExt.ext (hB_fst y).symm rfl))
            right_inv := fun a ↦ by ext; simp
            map_mul' := fun y₁ y₂ ↦ by
              ext
              rw [Subalgebra.coe_mul, e.map_mul, CentralExt.snd_mul, hB_fst y₁, hB_fst y₂,
                hθ_diag, add_zero]
              simp }
        exact IsSuperconnected.of_surjective eB.symm.toMulHom eB.symm.surjective hs_fib
      have hs : IsSuperconnected Q := isSuperconnected_of_quot_of_blocks hid α hs_q hblocks
      have hlat_fib : IsLatin (AffineLQ A (oneSubEnd f) f 0) :=
        (isLatin_affineLQ_of_isSuperconnected hs_fib).2
      have hlat_E : IsLatin E := isLatin_centralExt_of_isLatin_of_isLatin_fiber hlat_q hlat_fib
      have hlat : IsLatin Q := isLatin_of_mulEquiv e.symm hlat_E
      exact ⟨hreg, hs, hlat, hq⟩

/-- Sharp repair of `Theorem \ref{nilpotent CDSg_0}` (`Galois_3.tex:1290-1328`): a nilpotent
idempotent left quasigroup `Q` is both sharp and has CDSg iff `Q` is a semiregular
superconnected latin quandle. -/
theorem nilpotent_idempotent_sharp_cdsg_iff {Q : Type u} [LeftQuasigroup Q]
    (hnil : IsNilpotent Q) (hid : Quasigroup.IsIdempotent Q) :
    (IsSharp Q ∧ HasCDSg Q) ↔
      (IsSemiregular Q ∧ IsSuperconnected Q ∧ IsLatin Q ∧ IsQuandle Q) := by
  refine ⟨fun ⟨hsharp, hcdsg⟩ ↦ ?_,
    isSharp_and_hasCDSg_of_isSemiregular_of_isSuperconnected_of_isLatin_of_isQuandle⟩
  obtain ⟨n, hn⟩ := hnil
  exact nilpotent_idempotent_sharp_cdsg_forward n Q hn hid hsharp hcdsg

namespace CounterEx6

private def negEndZMod3 : ZMod 3 ≃+ ZMod 3 :=
  { toFun := fun a ↦ -a
    invFun := fun a ↦ -a
    left_inv := neg_neg
    right_inv := neg_neg
    map_add' := neg_add }

private def theta6 (p q : ProjTwo) : ZMod 3 :=
  if p.val = 1 ∧ q.val = 0 then 1 else 0

private def equivCentralExt :
    CounterEx6 ≃* CentralExt ProjTwo (ZMod 3) (oneSubEnd negEndZMod3) negEndZMod3 theta6 where
  toFun x := ⟨⟨x.fst⟩, x.snd⟩
  invFun p := ⟨p.fst.val, p.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    ext
    · rfl
    · change 2 * y.snd - x.snd + (if x.fst = 1 ∧ y.fst = 0 then 1 else 0) =
        (oneSubEnd negEndZMod3 x.snd + negEndZMod3 y.snd) + theta6 ⟨x.fst⟩ ⟨y.fst⟩
      have htwo : ∀ a : ZMod 3, (2 : ZMod 3) * a = -a := by decide
      have hsub : ∀ a : ZMod 3, a - -a = -a := by decide
      simp only [AffineLQ.oneSubEnd_apply, negEndZMod3, AddEquiv.coe_mk, Equiv.coe_fn_mk, theta6]
      rw [htwo y.snd, hsub x.snd]
      abel

private lemma term_realize_projTwo {n : ℕ} (t : leftQuasigroupLanguage.Term (Fin n)) :
    ∃ i : Fin n, ∀ v : Fin n → ProjTwo, t.realize v = v i := by
  induction t with
  | var j => exact ⟨j, fun _ ↦ rfl⟩
  | func op ts ih =>
    cases op with
    | mul =>
      obtain ⟨i, hi⟩ := ih 1
      exact ⟨i, fun v ↦ by change (ts 0).realize v * (ts 1).realize v = v i; exact hi v⟩
    | ldiv =>
      obtain ⟨i, hi⟩ := ih 1
      exact ⟨i, fun v ↦ by
        change LeftQuasigroup.ldiv ((ts 0).realize v) ((ts 1).realize v) = v i
        exact hi v⟩

private lemma projTwo_isAbelianLQ : IsAbelianLQ ProjTwo := by
  rw [isAbelianLQ_iff, ← top_le_iff, le_centerCon_iff, isCentralCon_iff, centralizes_iff_term]
  intro n t x y z u _ _ htx
  obtain ⟨i, hi⟩ := term_realize_projTwo t
  simp only [Congruence.bot_rel, hi] at htx ⊢
  induction i using Fin.cases with
  | zero => rfl
  | succ _ => exact htx

private lemma not_isAbelianLQ : ¬ IsAbelianLQ CounterEx6 := by
  intro hab
  have hcent : IsCentralCon (centerCon CounterEx6) := isCentralCon_centerCon CounterEx6
  rw [isAbelianLQ_iff.mp hab, isCentralCon_iff, centralizes_iff_term] at hcent
  let t : leftQuasigroupLanguage.Term (Fin 2) :=
    Term.func LeftQuasigroupOp.mul ![Term.var 1, Term.var 0]
  have h0 : (⊥ : Con CounterEx6) (t.realize (Fin.cons ⟨1, 0⟩ ![⟨0, 0⟩]))
      (t.realize (Fin.cons ⟨1, 0⟩ ![⟨1, 0⟩])) := by
    change (⟨0, 0⟩ : CounterEx6) * ⟨1, 0⟩ = ⟨1, 0⟩ * ⟨1, 0⟩
    ext <;> simp
  have h1 := hcent 1 t ⟨1, 0⟩ ⟨0, 0⟩ ![⟨0, 0⟩] ![⟨1, 0⟩] trivial (fun _ ↦ trivial) h0
  change (⟨0, 0⟩ : CounterEx6) * ⟨0, 0⟩ = ⟨1, 0⟩ * ⟨0, 0⟩ at h1
  have hs := congrArg CounterEx6.snd h1
  simp only [CounterEx6.mul_snd] at hs
  exact absurd hs (by decide)

private lemma centerCon_eq_alphaProj : centerCon CounterEx6 = alphaProj := by
  have hle : alphaProj ≤ centerCon CounterEx6 := by
    have hker : (mulEquivToLang equivCentralExt.symm).congruenceOrderIso
        (Con.ker (CentralExt.proj₁ :
          CentralExt ProjTwo (ZMod 3) (oneSubEnd negEndZMod3) negEndZMod3 theta6 →ₙ*
            ProjTwo)) = alphaProj := by
      ext x y
      simp only [Equiv.congruenceOrderIso_apply_rel, mulEquivToLang_symm_apply, MulEquiv.symm_symm,
        Con.ker_rel, CentralExt.proj₁_apply, alphaProj_rel, equivCentralExt, MulEquiv.coe_mk,
        Equiv.coe_fn_mk, ProjTwo.mk.injEq]
    rw [← hker, le_centerCon_iff, isCentralCon_of_mulEquiv]
    exact isCentralCon_ker_proj₁
  let qCon := quotCon hle
  let qIso : Quot alphaProj ≃* ProjTwo := quotAlphaProjEquivProjTwo
  have hsimple : IsSimple (Quot alphaProj) :=
    ⟨⟨⟨quotMk alphaProj ⟨0, 0⟩, quotMk alphaProj ⟨1, 0⟩, fun h ↦
      absurd (show (0 : Fin 2) = 1 from quotMk_eq_iff.mp h) (by decide)⟩⟩, fun η ↦ by
      rcases ProjTwo.isSimple.2 ((mulEquivToLang qIso).congruenceOrderIso η) with hbot | htop
      · left
        have := congrArg (mulEquivToLang qIso).congruenceOrderIso.symm hbot
        simpa [OrderIso.symm_apply_apply, OrderIso.map_bot] using this
      · right
        have := congrArg (mulEquivToLang qIso).congruenceOrderIso.symm htop
        simpa [OrderIso.symm_apply_apply, OrderIso.map_top] using this⟩
  rcases hsimple.2 qCon with hbot | htop
  · refine le_antisymm ?_ hle
    intro x y hxy
    have hq : qCon (quotMk alphaProj x) (quotMk alphaProj y) := (quotCon_rel hle x y).mpr hxy
    rw [hbot, Congruence.bot_rel, quotMk_eq_iff] at hq
    exact hq
  · exfalso
    apply not_isAbelianLQ
    rw [isAbelianLQ_iff, ← top_le_iff]
    intro x y _
    have hq : qCon (quotMk alphaProj x) (quotMk alphaProj y) := by rw [htop]; trivial
    exact (quotCon_rel hle x y).mp hq

/-- `CounterEx6` is nilpotent of length `2`. -/
theorem isNilpotentOfLength_two : IsNilpotentOfLength CounterEx6 2 := by
  rw [isNilpotentOfLength_iff, upperCenter_succ, upperCenter_one, centerCon_eq_alphaProj]
  have hquot : IsAbelianLQ (Quot alphaProj) :=
    (isAbelianLQ_of_mulEquiv quotAlphaProjEquivProjTwo).mpr projTwo_isAbelianLQ
  rw [isAbelianLQ_iff.mp hquot, conCorrespondence_symm_apply_coe]
  ext x y
  simp

/-- `CounterEx6` is nilpotent (`Galois_3.tex:1290-1303`). -/
theorem isNilpotent : IsNilpotent CounterEx6 :=
  ⟨2, isNilpotentOfLength_two⟩

/-- `CounterEx6` is not semiregular. -/
theorem not_isSemiregular : ¬ IsSemiregular CounterEx6 := by
  intro hreg
  let d : lmlt CounterEx6 :=
    leftMulGen (⟨0, 0⟩ : CounterEx6) * (leftMulGen (⟨1, 0⟩ : CounterEx6))⁻¹
  have hd : d ∈ dis CounterEx6 := leftMulGen_mul_inv_mem_disRel trivial
  have hfix : d.1 ⟨1, 0⟩ = ⟨1, 0⟩ := by
    change (⟨0, 0⟩ : CounterEx6) * LeftQuasigroup.ldiv ⟨1, 0⟩ ⟨1, 0⟩ = ⟨1, 0⟩
    ext <;> simp
  have h1 := isSemiregular_iff.mp hreg ⟨1, 0⟩ d hd hfix
  have h0 : d.1 ⟨0, 0⟩ = ⟨0, 0⟩ := by rw [h1]; rfl
  change (⟨0, 0⟩ : CounterEx6) * LeftQuasigroup.ldiv ⟨1, 0⟩ ⟨0, 0⟩ = ⟨0, 0⟩ at h0
  have hs := congrArg CounterEx6.snd h0
  simp only [CounterEx6.mul_snd, CounterEx6.ldiv_snd, CounterEx6.ldiv_fst] at hs
  exact absurd hs (by decide)

/-- `CounterEx6` is not superconnected (it is not even connected). -/
theorem not_isSuperconnected : ¬ IsSuperconnected CounterEx6 := by
  intro hs
  obtain ⟨g, hg⟩ := (isConnected_iff.mp hs.isConnected) ⟨0, 0⟩ ⟨1, 0⟩
  have hfst : ∀ (u : lmlt CounterEx6) (y : CounterEx6), (u.1 y).fst = y.fst := by
    intro u
    induction u using lmlt_induction with
    | hgen _ => intro y; rfl
    | hone => intro y; rfl
    | hmul a b iha ihb =>
      intro y
      change (a.1 (b.1 y)).fst = y.fst
      rw [iha (b.1 y), ihb y]
    | hinv a iha =>
      intro y
      calc (a⁻¹.1 y).fst = (a.1 (a⁻¹.1 y)).fst := (iha (a⁻¹.1 y)).symm
        _ = y.fst := by rw [show a.1 (a⁻¹.1 y) = (a * a⁻¹).1 y from rfl, mul_inv_cancel]; rfl
  have h01 := congrArg fst hg
  rw [hfst g ⟨1, 0⟩] at h01
  exact absurd h01 (by decide)

/-- `CounterEx6` is not latin. -/
theorem not_isLatin : ¬ IsLatin CounterEx6 := by
  intro hl
  have heq : (⟨0, 0⟩ : CounterEx6) * ⟨1, 0⟩ = ⟨1, 0⟩ * ⟨1, 0⟩ := by ext <;> simp
  have h01 : (⟨0, 0⟩ : CounterEx6) = ⟨1, 0⟩ := (hl ⟨1, 0⟩).1 heq
  exact absurd (congrArg fst h01) (by decide)

/-- `CounterEx6` is not a quandle. -/
theorem not_isQuandle : ¬ IsQuandle CounterEx6 := by
  intro hq
  have hs : (2 : ZMod 3) = 1 := by
    simpa using congrArg CounterEx6.snd (hq.1 ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩)
  exact absurd hs (by decide)

end CounterEx6

/-- Refutation of literal `(i) → (ii)` in `Theorem \ref{nilpotent CDSg_0}`
(`Galois_3.tex:1290-1303`): `CounterEx6` is a nilpotent idempotent left quasigroup having CDSg
that is neither semiregular, superconnected, latin, nor a quandle. -/
theorem refuted_nilpotent_cdsg_i_imp_ii :
    ¬ ∀ (Q : Type) [LeftQuasigroup Q],
      IsNilpotent Q → Quasigroup.IsIdempotent Q → HasCDSg Q →
        IsSemiregular Q ∧ IsSuperconnected Q ∧ IsLatin Q ∧ IsQuandle Q := fun h ↦
  CounterEx6.not_isSemiregular
    (h CounterEx6 CounterEx6.isNilpotent CounterEx6.isIdempotent CounterEx6.hasCDSg).1

/-- Joint non-vacuity witness for `nilpotent_idempotent_sharp_cdsg_iff` and
`Theorem \ref{nilpotent CDSg_0}`: the 3-element symmetric affine quandle
$\mathrm{Aff}(\mathbb{Z}_3, 2, -1, 0)$ is nontrivial, nilpotent, idempotent, sharp, and has
CDSg (`Galois_3.tex:1290-1328`). -/
theorem exists_nontrivial_nilpotent_sharp_cdsg_quandle :
    ∃ (Q : Type) (_ : LeftQuasigroup Q),
      Nontrivial Q ∧ IsNilpotent Q ∧ Quasigroup.IsIdempotent Q ∧ IsSharp Q ∧ HasCDSg Q := by
  let f₃ : ZMod 3 ≃+ ZMod 3 :=
    { toFun := fun a ↦ -a
      invFun := fun a ↦ -a
      left_inv := neg_neg
      right_inv := neg_neg
      map_add' := neg_add }
  let Q₃ := AffineLQ (ZMod 3) (oneSubEnd f₃) f₃ 0
  have hid : Quasigroup.IsIdempotent Q₃ := AffineLQ.isQuandle_of_one_sub.2
  have hmul_eq : ∀ a b : Q₃, (a * b).val = 2 * a.val - b.val := fun a b ↦ by
    simp only [Q₃, AffineLQ.val_mul, AffineLQ.oneSubEnd_apply, f₃, AddEquiv.coe_mk,
      Equiv.coe_fn_mk, add_zero]
    ring
  have hfaith : IsFaithful Q₃ := by
    rw [isFaithful_iff]
    intro a b hab
    have h0 : 2 * a.val = 2 * b.val := by
      simpa only [LeftQuasigroup.leftMulPerm_apply, hmul_eq, sub_zero] using
        congrArg AffineLQ.val (DFunLike.congr_fun hab ⟨0⟩)
    clear hab
    ext
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    revert a b h0
    decide
  have hsimple : IsSimple Q₃ := by
    refine ⟨inferInstance, fun α ↦ ?_⟩
    have of_pair : ∀ (a b : ZMod 3), a ≠ b → α ⟨a⟩ ⟨b⟩ → α = ⊤ := fun a b hab hrel ↦ by
      ext ⟨x⟩ ⟨y⟩
      simp only [Congruence.top_rel, iff_true]
      have hthird : α ⟨a⟩ ⟨2 * a - b⟩ := by
        have hm := α.mul_equiv (α.refl ⟨a⟩) hrel
        have he1 : (⟨a⟩ : Q₃) * ⟨a⟩ = ⟨a⟩ := hid ⟨a⟩
        have he2 : (⟨a⟩ : Q₃) * ⟨b⟩ = ⟨2 * a - b⟩ := AffineLQ.ext (hmul_eq ⟨a⟩ ⟨b⟩)
        rwa [he1, he2] at hm
      have htri : ∀ z : ZMod 3, z = a ∨ z = b ∨ z = 2 * a - b := by
        clear hrel hthird x y
        revert a b hab
        decide
      have hmem : ∀ z : ZMod 3, α ⟨a⟩ ⟨z⟩ := fun z ↦ by
        rcases htri z with rfl | rfl | rfl <;> [exact α.refl _; exact hrel; exact hthird]
      exact α.trans (α.symm (hmem x)) (hmem y)
    by_cases h01 : α ⟨0⟩ ⟨1⟩
    · exact Or.inr (of_pair 0 1 (by decide) h01)
    · by_cases h02 : α ⟨0⟩ ⟨2⟩
      · exact Or.inr (of_pair 0 2 (by decide) h02)
      · by_cases h12 : α ⟨1⟩ ⟨2⟩
        · exact Or.inr (of_pair 1 2 (by decide) h12)
        · left
          ext ⟨a⟩ ⟨b⟩
          rw [Congruence.bot_rel]
          refine ⟨fun h ↦ ?_, fun h ↦ h ▸ α.refl _⟩
          by_cases hab : a = b
          · exact congrArg AffineLQ.mk hab
          · exfalso
            have hs := α.symm h
            fin_cases a <;> fin_cases b <;> first
              | exact absurd rfl hab
              | exact absurd h h01
              | exact absurd h h02
              | exact absurd h h12
              | exact absurd hs h01
              | exact absurd hs h02
              | exact absurd hs h12
  have hcay_ne : cayleyKernel Q₃ ≠ ⊤ := fun htop ↦ by
    have h01 : cayleyKernel Q₃ (⟨0⟩ : Q₃) ⟨1⟩ := by rw [htop]; trivial
    rw [hfaith, Setoid.bot_def] at h01
    exact absurd (congrArg AffineLQ.val h01) (by decide)
  have hcdsg : HasCDSg Q₃ :=
    hsimple.hasCDSg_of_isCayley_of_cayleyKernel_ne_top hfaith.isCayley hcay_ne
  have hsharp : IsSharp Q₃ := by
    intro α β hαβ hle
    rcases hsimple.2 α with rfl | rfl
    · rcases hsimple.2 β with rfl | rfl
      · rfl
      · exfalso
        have hq : cayleyKernel (Quot (⊥ : Con Q₃)) (quotMk ⊥ ⟨0⟩) (quotMk ⊥ ⟨1⟩) :=
          hle ((quotCon_rel hαβ ⟨0⟩ ⟨1⟩).mpr trivial)
        have h01 := cayleyKernel_rel_iff_forall.mp hq (quotMk ⊥ ⟨0⟩)
        rw [quotMk_mul, quotMk_mul, quotMk_eq_iff, Congruence.bot_rel] at h01
        have hval := congrArg AffineLQ.val h01
        rw [hmul_eq, hmul_eq] at hval
        exact absurd hval (by decide)
    · exact (top_le_iff.mp hαβ).symm
  have hnil : IsNilpotent Q₃ := by
    let e : Q₃ ≃* CentralExt PUnit.{1} (ZMod 3) (oneSubEnd f₃) f₃ (fun _ _ ↦ 0) :=
      (CentralExt.subsingletonEquivAffineLQ
        (Q := PUnit.{1}) (g := oneSubEnd f₃) (f := f₃) (fun _ _ ↦ (0 : ZMod 3))).symm
    have habel : IsAbelianLQ Q₃ := by
      rw [isAbelianLQ_of_mulEquiv e, isAbelianLQ_iff, ← top_le_iff, le_centerCon_iff]
      have hker : Con.ker (CentralExt.proj₁ :
          CentralExt PUnit.{1} (ZMod 3) (oneSubEnd f₃) f₃ (fun _ _ ↦ 0) →ₙ* PUnit.{1}) = ⊤ := by
        ext p q
        simp [Con.ker_rel]
      rw [← hker]
      exact isCentralCon_ker_proj₁
    exact habel.isNilpotent
  exact ⟨Q₃, inferInstance, inferInstance, hnil, hid, hsharp, hcdsg⟩

end NilpotentCDSgTheorem

end Papers.arxiv_2311_14574
