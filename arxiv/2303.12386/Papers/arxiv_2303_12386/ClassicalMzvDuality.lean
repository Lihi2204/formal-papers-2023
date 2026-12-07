module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masataka Satoh, "Generalized quasi-shuffle
   products", arXiv:2303.12386, https://arxiv.org/abs/2303.12386v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12386.ClassicalMzv
public import PaperLib.NumberTheory.MultipleZeta.IteratedIntegralPolylog
public import PaperLib.NumberTheory.MultipleZeta.QMultipleZeta

import PaperLib.NumberTheory.MultipleZeta.PosetIntegral
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Classical Multiple Zeta Value Duality Theorem

Formalization of Zagier's duality theorem for classical multiple zeta values
(Theorem 2.6, lines 344–350 of `main.tex`), proved under
standard Lean axioms:

$$\zeta(w) = \zeta(\tau(w)) \qquad \text{for all } w \in \mathfrak{H}^0,$$

where $\tau : \mathfrak{H} \to \mathfrak{H}$ is the $\mathbb{Q}$-linear anti-automorphism
exchanging $x \leftrightarrow y$. Statements are formulated directly on the canonical
`MultipleZeta.IsAdmissible` and `MultipleZeta.mzvDual` declarations from
`PaperLib.NumberTheory.MultipleZeta.QMultipleZeta`.

## Main declarations

- `isSatohZeroWord_satohWordOfIndex`, `exists_isAdmissibleIndex_of_isSatohZeroWord`: correspondence
  between words in $\mathfrak{H}^0$ and admissible compositions (`MultipleZeta.IsAdmissible`).
- `tauWord_satohWordOfIndex`, `satohTau_single_satohWordOfIndex`: combinatorial action of $\tau$ on
  basis words $z_{k_1} \cdots z_{k_r} = x^{k_1 - 1} y \cdots x^{k_r - 1} y$, showing
  $\tau(z_{k_1} \cdots z_{k_r}) = z_{k'_1} \cdots z_{k'_s}$ where
  $(k'_1, \dots, k'_s) = \mathrm{mzvDual}(k)$.
- `multipleZeta_mzvDual`: index-level duality $\zeta(k^\vee) = \zeta(k)$ for every admissible
  composition $k$, established via `MultipleZeta.iteratedIntegral_reverse` and dominated
  convergence on `MultipleZeta.orderPolytope`.
- `satohZeta_tau`: Theorem 2.6
  ($\zeta(\tau(w)) = \zeta(w)$ for all $w \in \mathfrak{H}^0$).
- `mzvDual_two_one`, `mzvDual_three_two`, `satohTau_satohZ_two_mul_one`,
  `satohZeta_tau_z2_z1`, `satohTau_satohZ_three_mul_two`, `satohZeta_tau_z3_z2`:
  concrete duality witnesses $\zeta(2, 1) = \zeta(3)$ and $\zeta(3, 2) = \zeta(2, 2, 1)$.

## Source correspondence

Section 2.1 (lines 332–350) of `main.tex`:
- Theorem 2.6 (lines 344–350): `satohZeta_tau`, `multipleZeta_mzvDual`,
  `tauWord_satohWordOfIndex`, `satohTau_single_satohWordOfIndex`, `satohZeta_tau_z2_z1`,
  `satohZeta_tau_z3_z2`.

## Formalization notes

None in Theorem 2.6 (lines 344–350).
-/

public section

namespace Papers.arxiv_2303_12386

open Filter MeasureTheory MultipleZeta Set
open scoped Topology

/-! ### Section 1: Admissible Compositions, Zagier Dual Index, and Word Action of $\tau$ -/

section AdmissibleAndDualIndex

private def localIsAdmissible (k : List ℕ) : Prop :=
  k = [] ∨ ∃ (k₁ : ℕ) (rest : List ℕ), k = k₁ :: rest ∧ 2 ≤ k₁ ∧ ∀ c ∈ rest, 1 ≤ c

private lemma isAdmissible_iff_local (k : List ℕ) :
    MultipleZeta.IsAdmissible k ↔ localIsAdmissible k := by
  cases k with
  | nil => simp [MultipleZeta.isAdmissible_nil, localIsAdmissible]
  | cons a rest =>
    rw [MultipleZeta.isAdmissible_cons, localIsAdmissible]
    simp

private lemma localIsAdmissible_reverse_singleton {k : ℕ}
    (hr : localIsAdmissible [k].reverse) : 2 ≤ k := by
  simp only [List.reverse_singleton, localIsAdmissible, List.cons_ne_self,
    List.cons.injEq, false_or] at hr
  rcases hr with ⟨k₁, rest, h1, hk₁, _⟩
  cases rest with
  | nil => rcases h1 with ⟨rfl, _⟩; exact hk₁
  | cons _ _ => simp at h1

private lemma localIsAdmissible_reverse_cons_cons {b a : ℕ} {rest : List ℕ}
    (hr : localIsAdmissible (b :: a :: rest).reverse) :
    localIsAdmissible (a :: rest).reverse ∧ 1 ≤ b := by
  have hrev : (b :: a :: rest).reverse = (a :: rest).reverse ++ [b] := by simp
  rw [hrev] at hr
  rcases hr with hnil | ⟨k₁, tl, heq, hk₁, htl⟩
  · cases (a :: rest).reverse <;> simp at hnil
  · cases hrev_ar : (a :: rest).reverse with
    | nil => simp at hrev_ar
    | cons u us =>
      rw [hrev_ar, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      refine ⟨Or.inr ⟨u, us, rfl, hk₁, fun x hx ↦ htl x (List.mem_append_left _ hx)⟩,
        htl b (List.mem_append_right _ (List.mem_singleton_self b))⟩

private lemma tauWord_of_x : tauWord (FreeMonoid.of HoffmanLetter.x) = FreeMonoid.of .y := by
  have h := satohTau_satohX
  rw [satohX_def, satohY_def, hoffmanX_def, hoffmanY_def, satohTau_single] at h
  have hc := congrArg (fun f : HoffmanAlgebra ↦ f.coeff (FreeMonoid.of HoffmanLetter.y)) h
  change (Finsupp.single (tauWord (FreeMonoid.of HoffmanLetter.x)) (1 : ℚ))
      (FreeMonoid.of HoffmanLetter.y) =
    (Finsupp.single (FreeMonoid.of HoffmanLetter.y) (1 : ℚ)) (FreeMonoid.of HoffmanLetter.y) at hc
  by_contra hne
  rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_same] at hc
  norm_num at hc

private lemma tauWord_of_y : tauWord (FreeMonoid.of HoffmanLetter.y) = FreeMonoid.of .x := by
  have h := satohTau_satohY
  rw [satohX_def, satohY_def, hoffmanX_def, hoffmanY_def, satohTau_single] at h
  have hc := congrArg (fun f : HoffmanAlgebra ↦ f.coeff (FreeMonoid.of HoffmanLetter.x)) h
  change (Finsupp.single (tauWord (FreeMonoid.of HoffmanLetter.y)) (1 : ℚ))
      (FreeMonoid.of HoffmanLetter.x) =
    (Finsupp.single (FreeMonoid.of HoffmanLetter.x) (1 : ℚ)) (FreeMonoid.of HoffmanLetter.x) at hc
  by_contra hne
  rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_same] at hc
  norm_num at hc

private lemma satohWordOfIndex_replicate_one (n : ℕ) :
    satohWordOfIndex (List.replicate n 1) = FreeMonoid.of HoffmanLetter.y ^ n := by
  induction n with
  | zero => simp [satohWordOfIndex_nil]
  | succ n ih =>
    rw [List.replicate_succ, satohWordOfIndex_cons, ih]
    simp [pow_succ']

private lemma tauWord_of_x_pow (n : ℕ) :
    tauWord (FreeMonoid.of HoffmanLetter.x ^ n) = FreeMonoid.of HoffmanLetter.y ^ n := by
  induction n with
  | zero => rw [pow_zero, tauWord_one, pow_zero]
  | succ n ih =>
    conv_lhs => rw [pow_succ, tauWord_mul, ih]
    rw [tauWord_of_x, ← pow_succ']

/-- Every admissible composition produces a word in Satoh's $\mathfrak{H}^0$. -/
lemma isSatohZeroWord_satohWordOfIndex {k : List ℕ} (hk : MultipleZeta.IsAdmissible k) :
    IsSatohZeroWord (satohWordOfIndex k) := by
  rcases (isAdmissible_iff_local k).mp hk with rfl | ⟨k₁, rest, rfl, hk₁, _⟩
  · rw [satohWordOfIndex_nil]; exact isSatohZeroWord_one
  · obtain ⟨d, rfl⟩ : ∃ d, k₁ = d + 2 := ⟨k₁ - 2, by omega⟩
    have hw : satohWordOfIndex ((d + 2) :: rest) =
        FreeMonoid.of HoffmanLetter.x *
          (FreeMonoid.of HoffmanLetter.x ^ d * FreeMonoid.of HoffmanLetter.y *
            satohWordOfIndex rest) := by
      simp [satohWordOfIndex_cons, pow_succ', mul_assoc]
    refine Or.inr ⟨by rw [hw, FreeMonoid.toList_mul]; simp, ?_⟩
    rcases isSatohOneWord_wordOfIndex ((d + 2) :: rest) with h1 | hlast
    · rw [hw] at h1
      have hlen := congrArg (List.length ∘ FreeMonoid.toList) h1
      simp [FreeMonoid.toList_mul] at hlen
    · exact hlast

/-- Every word $w \in \mathfrak{H}^0$ is `satohWordOfIndex k` for an admissible composition $k$. -/
lemma exists_isAdmissibleIndex_of_isSatohZeroWord {w : HoffmanWord} (hw : IsSatohZeroWord w) :
    ∃ k : List ℕ, MultipleZeta.IsAdmissible k ∧ w = satohWordOfIndex k := by
  rcases hw with rfl | ⟨hx, hy⟩
  · exact ⟨[], MultipleZeta.isAdmissible_nil, satohWordOfIndex_nil.symm⟩
  · let ks : List ℕ+ := satohPosIndexEquiv.symm ⟨w, Or.inr hy⟩
    have hw_eq : satohWordOfIndex (ks.map PNat.val) = w := by
      rw [← satohPosIndexEquiv_apply]
      exact congrArg Subtype.val (satohPosIndexEquiv.apply_symm_apply ⟨w, Or.inr hy⟩)
    cases hks : ks with
    | nil =>
      rw [hks, List.map_nil, satohWordOfIndex_nil] at hw_eq
      subst hw_eq; simp at hx
    | cons k₁ rest =>
      refine ⟨(k₁ :: rest).map PNat.val,
        (MultipleZeta.isAdmissible_cons k₁.val (rest.map PNat.val)).mpr ⟨?_, ?_⟩, ?_⟩
      · by_contra hlt
        have hk1 : k₁.val = 1 := by have := k₁.pos; omega
        rw [hks, List.map_cons, hk1, satohWordOfIndex_cons, Nat.sub_self, pow_zero, one_mul]
          at hw_eq
        rw [← hw_eq, FreeMonoid.toList_mul] at hx; simp at hx
      · intro c hc; rcases List.mem_map.mp hc with ⟨a, _, rfl⟩; exact a.pos
      · rw [← hks, hw_eq]

private def mzvDualRev : List ℕ → List ℕ
  | [] => []
  | [k] => 2 :: List.replicate (k - 2) 1
  | b :: a :: rest =>
      if b ≤ 1 then
        match mzvDualRev (a :: rest) with
        | [] => []
        | c :: cs => (c + 1) :: cs
      else
        (2 :: List.replicate (b - 2) 1) ++ mzvDualRev (a :: rest)

private def localMzvDual (k : List ℕ) : List ℕ :=
  mzvDualRev k.reverse

private lemma localIsAdmissible_mzvDualRev : ∀ (r : List ℕ),
    r ≠ [] → localIsAdmissible r.reverse →
    ∃ c cs, mzvDualRev r = c :: cs ∧ 2 ≤ c ∧ ∀ x ∈ cs, 1 ≤ x
  | [], hne, _ => absurd rfl hne
  | [k], _, hr => by
    have _ := localIsAdmissible_reverse_singleton hr
    exact ⟨2, List.replicate (k - 2) 1, rfl, le_rfl,
      fun x hx ↦ by rw [List.eq_of_mem_replicate hx]⟩
  | b :: a :: rest, _, hr => by
    obtain ⟨hr1, hb1⟩ := localIsAdmissible_reverse_cons_cons hr
    obtain ⟨c, cs, heq, hc, hcs⟩ := localIsAdmissible_mzvDualRev (a :: rest) (by simp) hr1
    rw [mzvDualRev, heq]
    split_ifs with hb
    · exact ⟨c + 1, cs, rfl, by omega, hcs⟩
    · refine ⟨2, List.replicate (b - 2) 1 ++ c :: cs, rfl, le_rfl, fun x hx ↦ ?_⟩
      rcases List.mem_append.mp hx with hx1 | hx2
      · rw [List.eq_of_mem_replicate hx1]
      · rcases List.mem_cons.mp hx2 with rfl | hx3
        · omega
        · exact hcs x hx3

private lemma mzvDualRev_replicate_one_append (d m : ℕ) :
    mzvDualRev (List.replicate d 1 ++ [m + 2]) = (d + 2) :: List.replicate m 1 := by
  induction d with
  | zero => simp [mzvDualRev]
  | succ d ih =>
    cases htail : List.replicate d 1 ++ [m + 2] with
    | nil => simp at htail
    | cons a rest =>
      rw [htail] at ih
      simp only [List.replicate_succ, List.cons_append, htail, mzvDualRev, le_refl, ↓reduceIte, ih]

private lemma mzvDualRev_append : ∀ (r s : List ℕ),
    localIsAdmissible r.reverse → s ≠ [] →
    mzvDualRev (r ++ s) = mzvDualRev r ++ mzvDualRev s
  | [], _, _, _ => by simp [mzvDualRev]
  | [k], s, hr, hs => by
    have hk : 2 ≤ k := localIsAdmissible_reverse_singleton hr
    rcases List.exists_cons_of_ne_nil hs with ⟨a, s', rfl⟩
    have hnot : ¬ k ≤ 1 := by omega
    simp [mzvDualRev, hnot]
  | b :: a :: r', s, hr, hs => by
    obtain ⟨hr1, _⟩ := localIsAdmissible_reverse_cons_cons hr
    obtain ⟨c, cs, heq, _, _⟩ := localIsAdmissible_mzvDualRev (a :: r') (by simp) hr1
    have ih := mzvDualRev_append (a :: r') s hr1 hs
    rw [List.cons_append, heq] at ih
    simp only [List.cons_append, mzvDualRev, ih, heq]
    split_ifs <;> simp

private lemma mzvDualRev_append_block (m d : ℕ) {rest : List ℕ} (hrest : localIsAdmissible rest) :
    localMzvDual ((m + 2) :: List.replicate d 1 ++ rest) =
      localMzvDual rest ++ (d + 2) :: List.replicate m 1 := by
  have hrev : ((m + 2) :: List.replicate d 1 ++ rest).reverse =
      rest.reverse ++ (List.replicate d 1 ++ [m + 2]) := by
    simp [List.append_assoc]
  have hrest' : localIsAdmissible rest.reverse.reverse := by
    simpa only [List.reverse_reverse] using hrest
  rw [localMzvDual, hrev, mzvDualRev_append rest.reverse (List.replicate d 1 ++ [m + 2]) hrest'
    (by simp), mzvDualRev_replicate_one_append]
  rfl

private lemma takeWhile_eq_one_eq_replicate (l : List ℕ) :
    l.takeWhile (· == 1) = List.replicate (l.takeWhile (· == 1)).length 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.takeWhile_cons]
    split_ifs with hx
    · rw [beq_iff_eq.mp hx, List.length_cons, List.replicate_succ]
      exact congrArg (1 :: ·) ih
    · rfl

private lemma head_dropWhile_ne_one : ∀ (l : List ℕ) {b : ℕ} {rest' : List ℕ},
    l.dropWhile (· == 1) = b :: rest' → b ≠ 1
  | [], _, _, h => by simp at h
  | x :: xs, b, rest', h => by
    simp only [List.dropWhile_cons] at h
    split_ifs at h with hx
    · exact head_dropWhile_ne_one xs h
    · cases h
      simpa using hx

private lemma mzvDual_eq_localMzvDual {k : List ℕ} (hk : MultipleZeta.IsAdmissible k) :
    MultipleZeta.mzvDual k = localMzvDual k := by
  suffices h : ∀ n : ℕ, ∀ k : List ℕ, k.length ≤ n → MultipleZeta.IsAdmissible k →
      MultipleZeta.mzvDual k = localMzvDual k from h k.length k le_rfl hk
  intro n
  induction n with
  | zero =>
    intro k hlen _
    cases k with
    | nil => rw [MultipleZeta.mzvDual_nil]; rfl
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro k hlen hk
    cases k with
    | nil => rw [MultipleZeta.mzvDual_nil]; rfl
    | cons a tl =>
      obtain ⟨ha, htl⟩ := (MultipleZeta.isAdmissible_cons a tl).mp hk
      obtain ⟨m, rfl⟩ : ∃ m, a = m + 2 := ⟨a - 2, by omega⟩
      let ones := tl.takeWhile (· == 1)
      let rest := tl.dropWhile (· == 1)
      have hsplit : ones ++ rest = tl := List.takeWhile_append_dropWhile
      have hones_eq : ones = List.replicate ones.length 1 := takeWhile_eq_one_eq_replicate tl
      have hrest_mem : ∀ c ∈ rest, 1 ≤ c := fun c hc ↦
        htl c (hsplit ▸ List.mem_append_right ones hc)
      have hrest_adm : MultipleZeta.IsAdmissible rest := by
        cases hrest_eq : rest with
        | nil => exact MultipleZeta.isAdmissible_nil
        | cons b rest' =>
          refine (MultipleZeta.isAdmissible_cons b rest').mpr ⟨?_, fun c hc ↦
            hrest_mem c (hrest_eq ▸ List.mem_cons_of_mem b hc)⟩
          have hb1 : 1 ≤ b := hrest_mem b (hrest_eq ▸ List.mem_cons_self)
          have hbne1 : b ≠ 1 := head_dropWhile_ne_one tl hrest_eq
          omega
      have hrest_len : rest.length ≤ n := by
        have hlen_split : ones.length + rest.length = tl.length := by
          rw [← List.length_append, hsplit]
        simp only [List.length_cons] at hlen
        omega
      have hk_eq : (m + 2) :: tl = (m + 2) :: List.replicate ones.length 1 ++ rest := by
        rw [List.cons_append, ← hones_eq, hsplit]
      rw [hk_eq, MultipleZeta.mzvDual_cons_block m ones.length hrest_adm,
        ih rest hrest_len hrest_adm,
        mzvDualRev_append_block m ones.length ((isAdmissible_iff_local rest).mp hrest_adm)]

private lemma tauWord_satohWordOfIndex_singleton {b : ℕ} (hb : 2 ≤ b) :
    tauWord (satohWordOfIndex [b]) = satohWordOfIndex (2 :: List.replicate (b - 2) 1) := by
  have hb1 : b - 1 = (b - 2) + 1 := by omega
  rw [satohWordOfIndex_cons, satohWordOfIndex_nil, mul_one, tauWord_mul, tauWord_of_x_pow,
    tauWord_of_y, satohWordOfIndex_cons, satohWordOfIndex_replicate_one, hb1, pow_succ',
    show (2 : ℕ) - 1 = 1 from rfl, pow_one, mul_assoc]

private lemma tauWord_satohWordOfIndex_rev : ∀ (r : List ℕ),
    localIsAdmissible r.reverse →
    tauWord (satohWordOfIndex r.reverse) = satohWordOfIndex (mzvDualRev r)
  | [], _ => by simp [satohWordOfIndex_nil, tauWord_one, mzvDualRev]
  | [k], hr => tauWord_satohWordOfIndex_singleton (localIsAdmissible_reverse_singleton hr)
  | b :: a :: rest, hr => by
    obtain ⟨hr1, hb1⟩ := localIsAdmissible_reverse_cons_cons hr
    obtain ⟨c, cs, heq, _, _⟩ := localIsAdmissible_mzvDualRev (a :: rest) (by simp) hr1
    have hrev : (b :: a :: rest).reverse = (a :: rest).reverse ++ [b] := by simp
    rw [hrev, satohWordOfIndex_append, tauWord_mul,
      tauWord_satohWordOfIndex_rev (a :: rest) hr1, mzvDualRev, heq]
    split_ifs with hb
    · have hb_eq : b = 1 := by omega
      subst hb_eq
      have h1 : tauWord (satohWordOfIndex [1]) = FreeMonoid.of HoffmanLetter.x := by
        rw [satohWordOfIndex_cons, satohWordOfIndex_nil, Nat.sub_self, pow_zero, one_mul,
          mul_one, tauWord_of_y]
      rw [h1, satohWordOfIndex_cons, satohWordOfIndex_cons, ← mul_assoc, ← mul_assoc,
        ← pow_succ', show c - 1 + 1 = c + 1 - 1 by omega]
    · rw [tauWord_satohWordOfIndex_singleton (by omega), satohWordOfIndex_append]

/-- Word-level duality on admissible index words:
$\tau(x^{k_1 - 1} y \cdots x^{k_r - 1} y) = x^{k'_1 - 1} y \cdots x^{k'_s - 1} y$
where $(k'_1, \dots, k'_s) = k^\vee$. -/
theorem tauWord_satohWordOfIndex {k : List ℕ} (hk : MultipleZeta.IsAdmissible k) :
    tauWord (satohWordOfIndex k) = satohWordOfIndex (MultipleZeta.mzvDual k) := by
  rw [mzvDual_eq_localMzvDual hk]
  have hk' : localIsAdmissible k.reverse.reverse := by
    simpa only [List.reverse_reverse] using (isAdmissible_iff_local k).mp hk
  simpa only [List.reverse_reverse, localMzvDual] using tauWord_satohWordOfIndex_rev k.reverse hk'

/-- Algebra-level action of `satohTau` on basis words indexed by admissible compositions. -/
theorem satohTau_single_satohWordOfIndex {k : List ℕ} (hk : MultipleZeta.IsAdmissible k) :
    satohTau (MonoidAlgebra.single (satohWordOfIndex k) 1) =
      MonoidAlgebra.single (satohWordOfIndex (MultipleZeta.mzvDual k)) 1 := by
  rw [satohTau_single, tauWord_satohWordOfIndex hk]

end AdmissibleAndDualIndex

/-! ### Section 2: Boolean Form Encoding and Reversal Symmetry of `singleMplForms` -/

section BooleanForms

private noncomputable def formOfBool : Bool → ℂ → ℂ
  | false => invForm
  | true => oneSubForm 1

private def blockBools (k : ℕ) : List Bool :=
  true :: List.replicate (k - 1) false

private def revMplBools (r : List ℕ) : List Bool :=
  (r.map blockBools).flatten

private def singleMplBools (k : List ℕ) : List Bool :=
  revMplBools k.reverse

private def revBoolAt (l : List Bool) (i : Fin l.length) : Bool :=
  l.reverse[i.1]'(by simp)

private lemma revBoolAt_of_eq_zero {l : List Bool} (h : 0 < l.length)
    (i : Fin l.length) (hi : i.1 = 0) :
    revBoolAt l i = l[l.length - 1]'(Nat.sub_lt h Nat.zero_lt_one) := by
  simp [revBoolAt, hi]

private lemma revBoolAt_last {l : List Bool} (h : 0 < l.length) :
    revBoolAt l ⟨l.length - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = l[0]'h := by
  simp [revBoolAt]

private lemma formOfBool_not (b : Bool) (t : ℂ) :
    formOfBool (!b) t = formOfBool b (1 - t) := by
  cases b <;> simp [formOfBool, invForm_apply, oneSubForm_apply]

private lemma singleMplForms_eq_map (k : List ℕ) :
    singleMplForms k = (singleMplBools k).map formOfBool := by
  simp [singleMplForms_def, singleMplBools, revMplBools, List.map_flatten, List.map_map,
    Function.comp_def, mplBlockForms_def, blockBools, formOfBool]

private lemma revSingleMplForms_getElem (k : List ℕ) (j : ℕ)
    (hj : j < (singleMplForms k).length) :
    (singleMplForms k).reverse[j]'(by simp [hj]) =
      formOfBool ((singleMplBools k).reverse[j]'(by simpa [singleMplForms_eq_map] using hj)) := by
  simp only [singleMplForms_eq_map, List.getElem_reverse, List.getElem_map, List.length_map]

private lemma revMplBools_append (r₁ r₂ : List ℕ) :
    revMplBools (r₁ ++ r₂) = revMplBools r₁ ++ revMplBools r₂ := by
  simp [revMplBools]

private lemma singleMplBools_length {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c) :
    (singleMplBools k).length = k.sum := by
  suffices h : ∀ r : List ℕ, (∀ c ∈ r, 1 ≤ c) → (revMplBools r).length = r.sum by
    rw [singleMplBools, h k.reverse fun c hc ↦ hk c (List.mem_reverse.mp hc), List.sum_reverse]
  intro r hr
  induction r with
  | nil => rfl
  | cons a rest ih =>
    have ha : 1 ≤ a := hr a List.mem_cons_self
    simp only [revMplBools, List.map_cons, List.flatten_cons, List.length_append, blockBools,
      List.length_cons, List.length_replicate, List.sum_cons] at ih ⊢
    rw [ih fun c hc ↦ hr c (List.mem_cons_of_mem a hc)]
    omega

private lemma singleMplBools_head_eq_true {k : List ℕ} (hne : k ≠ []) :
    (singleMplBools k).head? = some true := by
  induction k using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton _ _ _ => simp [singleMplBools, revMplBools, blockBools]

private lemma singleMplBools_getElem_zero {k : List ℕ} (hne : k ≠ [])
    (h : 0 < (singleMplBools k).length) : (singleMplBools k)[0]'h = true := by
  induction k using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton _ _ _ => simp [singleMplBools, revMplBools, blockBools]

private lemma singleMplBools_getElem_last {k : List ℕ} (hk : MultipleZeta.IsAdmissible k)
    (hne : k ≠ []) (h : 0 < (singleMplBools k).length) :
    (singleMplBools k)[(singleMplBools k).length - 1]'(Nat.sub_lt h Nat.zero_lt_one) = false := by
  rcases (isAdmissible_iff_local k).mp hk with rfl | ⟨k₁, rest, rfl, hk₁, _⟩
  · exact absurd rfl hne
  · have hk1 : k₁ - 1 = (k₁ - 2) + 1 := by omega
    cases hd : k₁ - 2 with
    | zero => simp [singleMplBools, revMplBools, blockBools, hk1, hd]
    | succ m =>
      simp only [singleMplBools, List.reverse_cons, revMplBools, List.map_append,
        List.map_singleton, List.flatten_append, List.flatten_singleton, blockBools, hk1, hd,
        List.replicate_succ']
      rw [List.getElem_append_right (by simp)]
      simp

private lemma true_cons_replicate_true_append_false (m : ℕ) :
    true :: (List.replicate m true ++ [false]) = List.replicate m true ++ [true, false] := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ]; exact congrArg (true :: ·) ih

private lemma revMplBools_singleton_dual {b : ℕ} (hb : 2 ≤ b) :
    (blockBools b).reverse.map Bool.not = revMplBools (2 :: List.replicate (b - 2) 1).reverse := by
  have hb1 : b - 1 = (b - 2) + 1 := by omega
  have hrep : revMplBools (List.replicate (b - 2) 1) = List.replicate (b - 2) true := by
    induction b - 2 with
    | zero => rfl
    | succ m ih =>
      simp only [List.replicate_succ, revMplBools, List.map_cons, List.flatten_cons, blockBools,
        Nat.sub_self, List.replicate_zero, List.singleton_append] at ih ⊢
      rw [ih]
  simp only [blockBools, hb1, List.replicate_succ', List.reverse_cons, List.reverse_append,
    List.reverse_replicate, List.map_append, List.map_cons, List.map_nil, List.map_replicate,
    Bool.not_true, Bool.not_false, revMplBools_append, hrep]
  simp [revMplBools, blockBools, true_cons_replicate_true_append_false]

private lemma revMplBools_mzvDualRev : ∀ (r : List ℕ),
    localIsAdmissible r.reverse →
    (revMplBools r).reverse.map Bool.not = revMplBools (mzvDualRev r).reverse
  | [], _ => rfl
  | [k], hr => by
    simpa only [revMplBools, List.map_singleton, List.flatten_singleton, mzvDualRev] using
      revMplBools_singleton_dual (localIsAdmissible_reverse_singleton hr)
  | b :: a :: rest, hr => by
    obtain ⟨hr1, hb1⟩ := localIsAdmissible_reverse_cons_cons hr
    obtain ⟨c, cs, heq, hc, _⟩ := localIsAdmissible_mzvDualRev (a :: rest) (by simp) hr1
    have hstep : revMplBools (b :: a :: rest) = blockBools b ++ revMplBools (a :: rest) := by
      simp [revMplBools]
    rw [hstep, List.reverse_append, List.map_append, revMplBools_mzvDualRev (a :: rest) hr1,
      mzvDualRev, heq]
    split_ifs with hb
    · have hb_eq : b = 1 := by omega
      subst hb_eq
      have h1 : (blockBools 1).reverse.map Bool.not = [false] := rfl
      have hrep_c : List.replicate (c - 1) false ++ [false] = List.replicate c false := by
        conv_rhs => rw [show c = (c - 1) + 1 by omega]
        rw [List.replicate_succ']
      have hblock_succ : blockBools c ++ [false] = blockBools (c + 1) := by
        simp [blockBools, hrep_c]
      rw [h1, List.reverse_cons, List.reverse_cons, revMplBools_append, List.append_assoc,
        revMplBools_append, show revMplBools [c] = blockBools c by simp [revMplBools],
        hblock_succ, show blockBools (c + 1) = revMplBools [c + 1] by simp [revMplBools]]
    · rw [revMplBools_singleton_dual (by omega), List.reverse_append, revMplBools_append]

private lemma singleMplBools_mzvDual {k : List ℕ} (hk : MultipleZeta.IsAdmissible k) :
    (singleMplBools (MultipleZeta.mzvDual k)).reverse = (singleMplBools k).map Bool.not := by
  rw [mzvDual_eq_localMzvDual hk]
  have hk' : localIsAdmissible k.reverse.reverse := by
    simpa only [List.reverse_reverse] using (isAdmissible_iff_local k).mp hk
  have hrev := congrArg List.reverse (revMplBools_mzvDualRev k.reverse hk')
  rw [List.map_reverse, List.reverse_reverse] at hrev
  exact hrev.symm

private lemma singleMplForms_mzvDual {k : List ℕ} (hk : MultipleZeta.IsAdmissible k) :
    singleMplForms (MultipleZeta.mzvDual k) =
      (singleMplForms k).reverse.map (fun f t ↦ f (1 - t)) := by
  rw [singleMplForms_eq_map, singleMplForms_eq_map]
  conv_rhs => rw [← List.map_reverse, List.map_map]
  have hrew : (singleMplBools k).reverse.map ((fun f t ↦ f (1 - t)) ∘ formOfBool) =
      ((singleMplBools k).reverse.map Bool.not).map formOfBool := by
    rw [List.map_map]
    exact List.map_congr_left fun b _ ↦ funext fun t ↦ (formOfBool_not b t).symm
  have h1 : singleMplBools (MultipleZeta.mzvDual k) = (singleMplBools k).reverse.map Bool.not := by
    have h2 := congrArg List.reverse (singleMplBools_mzvDual hk)
    simpa only [List.reverse_reverse, List.map_reverse] using h2
  rw [hrew, ← h1]

end BooleanForms

/-! ### Section 3: Open Simplex Representation and Analytic Duality `multipleZeta_mzvDual` -/

section AnalyticDuality

private def openSimplex (N : ℕ) (a b : ℝ) : Set (Fin N → ℝ) :=
  {t | (∀ i, t i ∈ Set.Ioo a b) ∧ StrictAnti t}

private lemma measurableSet_openSimplex (N : ℕ) (a b : ℝ) :
    MeasurableSet (openSimplex N a b) := by
  have heq : openSimplex N a b = (⋂ i : Fin N, {t : Fin N → ℝ | t i ∈ Set.Ioo a b}) ∩
      ⋂ p : Fin N × Fin N, {t : Fin N → ℝ | p.1 < p.2 → t p.2 < t p.1} := by
    ext t
    simp only [openSimplex, mem_ofPred_eq, mem_inter_iff, mem_iInter, Prod.forall]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j hij ↦ h2 hij⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun hij ↦ h2 hij⟩⟩
  rw [heq]
  refine MeasurableSet.inter
    (MeasurableSet.iInter fun i ↦ measurableSet_Ioo.preimage (measurable_pi_apply i))
    (MeasurableSet.iInter fun p ↦ ?_)
  by_cases hp : p.1 < p.2
  · simp only [hp, forall_const]
    exact (isOpen_lt (continuous_apply p.2) (continuous_apply p.1)).measurableSet
  · simp only [hp, IsEmpty.forall_iff, ofPred_true, MeasurableSet.univ]

private lemma openSimplex_zero_one_eq_orderPolytope (N : ℕ) :
    openSimplex N 0 1 = orderPolytope (Fin N) := by
  ext t
  simp only [openSimplex, mem_ofPred_eq, mem_orderPolytope_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j hlt ↦ h2 hlt⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j hlt ↦ h2 j i hlt⟩⟩

private lemma openSimplex_subset_zero_one {N : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    openSimplex N a b ⊆ orderPolytope (Fin N) := by
  rw [← openSimplex_zero_one_eq_orderPolytope]
  exact fun _ ht ↦ ⟨fun i ↦ Set.Ioo_subset_Ioo ha hb (ht.1 i), ht.2⟩

private lemma openSimplex_congr_preimage {M N : ℕ} (h : M = N) (a b : ℝ) :
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finCongr h)) ⁻¹' openSimplex N a b =
      openSimplex M a b := by
  ext t; simp only [mem_preimage, openSimplex, mem_ofPred_eq]
  change ((∀ i : Fin N, t (i.cast h.symm) ∈ Set.Ioo a b) ∧
      StrictAnti fun i : Fin N ↦ t (i.cast h.symm)) ↔
    (∀ i : Fin M, t i ∈ Set.Ioo a b) ∧ StrictAnti t
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by simpa using h1 (i.cast h),
      fun i j hij ↦ by simpa using h2 (show i.cast h < j.cast h from hij)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 (i.cast h.symm),
      fun i j hij ↦ h2 (show i.cast h.symm < j.cast h.symm from hij)⟩⟩

private lemma integrableOn_openSimplex_congr {M N : ℕ} (h : M = N) (a b : ℝ)
    {f : (Fin N → ℝ) → ℂ} (hf : IntegrableOn f (openSimplex N a b)) :
    IntegrableOn (fun t : Fin M → ℝ ↦ f (fun j ↦ t (j.cast h.symm))) (openSimplex M a b) := by
  let em : (Fin M → ℝ) ≃ᵐ (Fin N → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finCongr h)
  have hmp : MeasurePreserving em volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (finCongr h)
  have h1 := (hmp.integrableOn_comp_preimage em.measurableEmbedding
    (s := openSimplex N a b)).mpr hf
  rwa [openSimplex_congr_preimage] at h1

private lemma setIntegral_openSimplex_congr {M N : ℕ} (h : M = N) (a b : ℝ)
    (f : (Fin N → ℝ) → ℂ) :
    (∫ t in openSimplex N a b, f t) =
      ∫ t in openSimplex M a b, f (fun j ↦ t (j.cast h.symm)) := by
  let em : (Fin M → ℝ) ≃ᵐ (Fin N → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finCongr h)
  have hmp : MeasurePreserving em volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (finCongr h)
  rw [← hmp.setIntegral_preimage_emb em.measurableEmbedding _ (openSimplex N a b),
    openSimplex_congr_preimage]
  rfl

private lemma integral_openSimplex_succ {N : ℕ} {a b : ℝ}
    {F : (Fin (N + 1) → ℝ) → ℂ} (hF : IntegrableOn F (openSimplex (N + 1) a b)) :
    (∫ s in openSimplex (N + 1) a b, F s) =
      ∫ u in Set.Ioo a b, ∫ t in openSimplex N a u, F (Fin.cons u t) := by
  let e : (Fin (N + 1) → ℝ) ≃ᵐ ℝ × (Fin N → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0
  let S : Set (ℝ × (Fin N → ℝ)) := {p | p.1 ∈ Set.Ioo a b ∧ p.2 ∈ openSimplex N a p.1}
  have hpre : e ⁻¹' S = openSimplex (N + 1) a b := by
    ext s
    simp only [mem_preimage, S, mem_ofPred_eq, openSimplex, e,
      MeasurableEquiv.piFinSuccAbove_apply]
    refine ⟨fun ⟨hs0, htail, hanti⟩ ↦ ⟨Fin.cases hs0 fun i ↦
        ⟨(htail i).1, (htail i).2.trans hs0.2⟩, fun i j ↦ ?_⟩,
      fun ⟨hs, hanti⟩ ↦ ⟨hs 0, fun i ↦ ⟨(hs i.succ).1, hanti (Fin.succ_pos i)⟩,
        fun i j hij ↦ hanti (Fin.succ_lt_succ_iff.mpr hij)⟩⟩
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
    · exact (lt_irrefl _ hij).elim
    · exact (htail j').2
    · exact (not_lt_of_gt (Fin.succ_pos i') hij).elim
    · exact hanti (Fin.succ_lt_succ_iff.mp hij)
  let G : ℝ × (Fin N → ℝ) → ℂ := S.indicator fun p ↦ F (Fin.cons p.1 p.2)
  have hcomp : (openSimplex (N + 1) a b).indicator F = fun s ↦ G (e s) := by
    ext s; by_cases hs : s ∈ openSimplex (N + 1) a b
    · have hmem : e s ∈ S := by rwa [← mem_preimage, hpre]
      rw [Set.indicator_of_mem hs]; change _ = S.indicator _ (e s)
      rw [Set.indicator_of_mem hmem]
      congr 1; ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    · have hnmem : e s ∉ S := by rwa [← mem_preimage, hpre]
      rw [Set.indicator_of_notMem hs]; change _ = S.indicator _ (e s)
      rw [Set.indicator_of_notMem hnmem]
  have hG_int : Integrable G (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hcomp_int : Integrable (fun s ↦ G (e s)) volume := by
      rw [← hcomp, integrable_indicator_iff (measurableSet_openSimplex (N + 1) a b)]; exact hF
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mp hcomp_int
  rw [← integral_indicator (measurableSet_openSimplex (N + 1) a b), hcomp,
    hmp.integral_comp e.measurableEmbedding, Measure.volume_eq_prod, integral_prod G hG_int,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_); dsimp only
  by_cases hu : u ∈ Set.Ioo a b
  · rw [Set.indicator_of_mem hu, ← integral_indicator (measurableSet_openSimplex N a u)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ openSimplex N a u
    · rw [Set.indicator_of_mem ht]; change S.indicator _ (u, t) = _
      rw [Set.indicator_of_mem (⟨hu, ht⟩ : (u, t) ∈ S)]
    · rw [Set.indicator_of_notMem ht]; change S.indicator _ (u, t) = _
      rw [Set.indicator_of_notMem (fun h : (u, t) ∈ S ↦ ht h.2)]
  · rw [Set.indicator_of_notMem hu]
    have hzero : ∀ t : Fin N → ℝ, G (u, t) = 0 := fun t ↦
      Set.indicator_of_notMem (fun h : (u, t) ∈ S ↦ hu h.1) _
    simp only [hzero, integral_zero]

private lemma reverse_append_singleton_getElem_succ {α : Type*} (l : List α) (a : α)
    (m : ℕ) (hm : m < l.length) :
    (l ++ [a]).reverse[m + 1]'(by simp; omega) = l.reverse[m]'(by simp [hm]) := by
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.getElem_cons_succ]

private lemma iteratedIntegral_eq_openSimplex {a b : ℝ} (hab : a ≤ b) (fs : List (ℂ → ℂ))
    (hfs : ∀ f ∈ fs, ContinuousOn (fun u : ℝ ↦ f (u : ℂ)) (Set.Icc a b)) :
    iteratedIntegral (a : ℂ) (b : ℂ) fs =
      ∫ t in openSimplex fs.length a b,
        ∏ i : Fin fs.length, (fs.reverse[i.1]'(by simp)) (t i : ℂ) := by
  induction fs using List.reverseRecOn generalizing b with
  | nil =>
    have huniv : openSimplex ([] : List (ℂ → ℂ)).length a b = Set.univ := by
      ext t; simp [openSimplex, StrictAnti]
    have hemp : IsEmpty (Fin ([] : List (ℂ → ℂ)).length) :=
      ⟨fun i ↦ Nat.not_lt_zero i.1 i.2⟩
    have hpi : (Set.univ.pi fun _ : Fin ([] : List (ℂ → ℂ)).length ↦ (Set.univ : Set ℝ)) =
        Set.univ := by ext; simp
    rw [iteratedIntegral_nil, huniv, setIntegral_univ]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const, ← hpi,
      MeasureTheory.volume_pi_pi, Measure.real, ENNReal.toReal_one, one_smul]
  | append_singleton fs f ih =>
    have hfs' : ∀ g ∈ fs, ContinuousOn (fun u : ℝ ↦ g (u : ℂ)) (Set.Icc a b) :=
      fun g hg ↦ hfs g (List.mem_append_left _ hg)
    let F : (Fin (fs.length + 1) → ℝ) → ℂ :=
      fun s ↦ ∏ i : Fin (fs.length + 1),
        ((fs ++ [f]).reverse[i.1]'(by simp [Nat.le_of_lt_succ i.2])) (s i : ℂ)
    have hF_cont : ContinuousOn F (Set.univ.pi fun _ : Fin (fs.length + 1) ↦ Set.Icc a b) := by
      refine continuousOn_finsetProd Finset.univ fun i _ ↦ ?_
      have hmem : (fs ++ [f]).reverse[i.1]'(by simp [Nat.le_of_lt_succ i.2]) ∈ fs ++ [f] :=
        List.mem_reverse.mp (List.getElem_mem _)
      exact (hfs _ hmem).comp (continuous_apply i).continuousOn fun s hs ↦ hs i trivial
    have hF_int : IntegrableOn F (openSimplex (fs.length + 1) a b) :=
      (hF_cont.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
        fun s hs i _ ↦ Set.Ioo_subset_Icc_self (hs.1 i)
    rw [iteratedIntegral_concat, pathIntStep_ofReal, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo]
    have hrew : EqOn
        (fun u : ℝ ↦ iteratedIntegral (a : ℂ) (u : ℂ) fs * f (u : ℂ))
        (fun u : ℝ ↦ ∫ t in openSimplex fs.length a u, F (Fin.cons u t)) (Set.Ioo a b) :=
      fun u hu ↦ by
        dsimp only
        rw [ih hu.1.le fun g hg ↦ (hfs' g hg).mono (Set.Icc_subset_Icc_right hu.2.le),
          ← integral_mul_const]
        refine setIntegral_congr_fun (measurableSet_openSimplex fs.length a u) fun t _ ↦ ?_
        dsimp only [F]; rw [Fin.prod_univ_succ, mul_comm]
        congr 1
        · simp only [Fin.val_zero, Fin.cons_zero]
          exact congrArg (fun g : ℂ → ℂ ↦ g (u : ℂ)) (by simp)
        · refine Finset.prod_congr rfl fun x _ ↦ ?_
          simp only [Fin.val_succ, Fin.cons_succ,
            reverse_append_singleton_getElem_succ fs f x.1 x.2]
    rw [setIntegral_congr_fun measurableSet_Ioo hrew, ← integral_openSimplex_succ hF_int,
      setIntegral_openSimplex_congr (by simp : (fs ++ [f]).length = fs.length + 1) a b]
    refine setIntegral_congr_fun (measurableSet_openSimplex (fs ++ [f]).length a b) fun t _ ↦ ?_
    dsimp only [F]
    rw [← (finCongr (by simp : fs.length + 1 = (fs ++ [f]).length)).prod_comp]
    rfl

private lemma mplPosetForm_bool_eq_formOfBool (b : Bool) (u : ℝ) :
    mplPosetForm (if b then 1 else 0) u = formOfBool b (u : ℂ) := by
  cases b <;> simp [mplPosetForm_def, formOfBool, invForm_apply, oneSubForm_apply]

private lemma integrableOn_prod_formOfBool_orderPolytope {k : List ℕ}
    (hk : MultipleZeta.IsAdmissible k) (hne : k ≠ []) :
    IntegrableOn
      (fun t : Fin (singleMplBools k).length → ℝ ↦
        ∏ i : Fin (singleMplBools k).length, formOfBool (revBoolAt (singleMplBools k) i) (t i : ℂ))
      (orderPolytope (Fin (singleMplBools k).length)) := by
  have hpos : 0 < (singleMplBools k).length := by
    have hsum : 1 ≤ k.sum := by
      rcases (isAdmissible_iff_local k).mp hk with rfl | ⟨k₁, rest, rfl, hk₁, _⟩
      · exact absurd rfl hne
      · simp only [List.sum_cons]; omega
    rw [singleMplBools_length hk.pos]; omega
  let lastIdx : Fin (singleMplBools k).length :=
    ⟨(singleMplBools k).length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
  let δ : Fin (singleMplBools k).length → ℂ :=
    fun i ↦ if revBoolAt (singleMplBools k) i then 1 else 0
  have hint := integrableOn_mplPosetForm_orderPolytope
    (X := Fin (singleMplBools k).length) (δ := δ)
    (fun i ↦ by dsimp only [δ]; split_ifs <;> simp)
    (fun i hmin ↦ by
      have hle : (⟨0, hpos⟩ : Fin (singleMplBools k).length) ≤ i := Nat.zero_le i.1
      have hi0 : i.1 = 0 := Nat.eq_zero_of_le_zero (hmin hle)
      have hb0 : revBoolAt (singleMplBools k) i = false := by
        rw [revBoolAt_of_eq_zero hpos i hi0, singleMplBools_getElem_last hk hne hpos]
      simp [δ, hb0])
    (fun i hmax ↦ by
      have hilast : i = lastIdx :=
        Fin.ext (le_antisymm (Nat.le_pred_of_lt i.2) (hmax (Nat.le_pred_of_lt i.2)))
      subst hilast
      have hblast : revBoolAt (singleMplBools k) lastIdx = true := by
        rw [revBoolAt_last hpos, singleMplBools_getElem_zero hne hpos]
      simp [δ, hblast])
  refine hint.congr_fun (fun t _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_)
    (measurableSet_orderPolytope _)
  exact mplPosetForm_bool_eq_formOfBool (revBoolAt (singleMplBools k) i) (t i)

private lemma integrableOn_prod_formOfBool_openSimplex_zero {cs : List Bool}
    (hcs : cs = [] ∨ ∃ (h : 0 < cs.length), cs[0]'h = true) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    IntegrableOn
      (fun t : Fin cs.length → ℝ ↦ ∏ i : Fin cs.length, formOfBool (revBoolAt cs i) (t i : ℂ))
      (openSimplex cs.length 0 x) := by
  rcases hcs with rfl | ⟨hpos, hhead⟩
  · simp [IntegrableOn]
  · let δ : Fin cs.length → ℂ := fun i ↦ if revBoolAt cs i then (x : ℂ) else 0
    have hint_poly := integrableOn_mplPosetForm_orderPolytope (X := Fin cs.length) (δ := δ)
      (fun i ↦ by
        dsimp only [δ]; split_ifs
        · rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; exact hx1.le
        · simp)
      (fun i _ h1 ↦ by
        have hn : ‖δ i‖ < 1 := by
          dsimp only [δ]; split_ifs
          · rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; exact hx1
          · simp
        rw [h1, norm_one] at hn; exact lt_irrefl _ hn)
      (fun i hmax ↦ by
        let lastIdx : Fin cs.length := ⟨cs.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
        have hilast : i = lastIdx :=
          Fin.ext (le_antisymm (Nat.le_pred_of_lt i.2) (hmax (Nat.le_pred_of_lt i.2)))
        subst hilast
        have hblast : revBoolAt cs lastIdx = true := by
          rw [revBoolAt_last hpos]; exact hhead
        simp [δ, hblast, hx0.ne'])
    let em : (Fin cs.length → ℝ) ≃ᵐ (Fin cs.length → ℝ) :=
      MeasurableEquiv.piCongrRight fun _ ↦ (Homeomorph.mulLeft₀ x hx0.ne').toMeasurableEquiv
    have hem_apply : ∀ (r : Fin cs.length → ℝ) (i : Fin cs.length), em r i = x * r i :=
      fun _ _ ↦ rfl
    have himg : em '' openSimplex cs.length 0 1 = openSimplex cs.length 0 x := by
      ext t; simp only [mem_image, openSimplex, mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
        exact ⟨fun i ↦ ⟨mul_pos hx0 (hr1 i).1, mul_lt_of_lt_one_right hx0 (hr1 i).2⟩,
          fun i j hij ↦ mul_lt_mul_of_pos_left (hr2 hij) hx0⟩
      · rintro ⟨ht1, ht2⟩
        refine ⟨fun i ↦ x⁻¹ * t i, ⟨fun i ↦ ⟨mul_pos (inv_pos.mpr hx0) (ht1 i).1,
            (inv_mul_lt_iff₀ hx0).mpr (by simpa only [mul_one] using (ht1 i).2)⟩,
          fun i j hij ↦ mul_lt_mul_of_pos_left (ht2 hij) (inv_pos.mpr hx0)⟩,
          funext fun i ↦ mul_inv_cancel_left₀ hx0.ne' (t i)⟩
    have hint_1 : IntegrableOn
        (fun r : Fin cs.length → ℝ ↦ ∏ i : Fin cs.length, mplPosetForm (δ i) (r i))
        (openSimplex cs.length 0 1) := by
      rw [openSimplex_zero_one_eq_orderPolytope]; exact hint_poly
    have hcomp_int : IntegrableOn
        (fun t : Fin cs.length → ℝ ↦ ∏ i : Fin cs.length, mplPosetForm (δ i) (x⁻¹ * t i))
        (openSimplex cs.length 0 x) := by
      rw [← himg]
      have h1 : IntegrableOn
          (fun t : Fin cs.length → ℝ ↦ ∏ i : Fin cs.length, mplPosetForm (δ i) (x⁻¹ * t i))
          (em '' openSimplex cs.length 0 1) (Measure.map em volume) := by
        rw [integrableOn_map_equiv em, MeasurableEquiv.preimage_image]
        refine hint_1.congr_fun (fun r _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_)
          (measurableSet_openSimplex cs.length 0 1)
        rw [hem_apply, inv_mul_cancel_left₀ hx0.ne']
      have hem_eq : (em : (Fin cs.length → ℝ) → (Fin cs.length → ℝ)) = ((x : ℝ) • ·) :=
        funext fun r ↦ funext fun i ↦ smul_eq_mul x (r i)
      rw [hem_eq, Measure.map_addHaar_smul volume hx0.ne', IntegrableOn, Measure.restrict_smul]
        at h1
      exact (integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top).mp h1
    have hmul : IntegrableOn
        (fun t : Fin cs.length → ℝ ↦
          (x : ℂ)⁻¹ ^ cs.length * ∏ i : Fin cs.length, mplPosetForm (δ i) (x⁻¹ * t i))
        (openSimplex cs.length 0 x) :=
      hcomp_int.const_mul ((x : ℂ)⁻¹ ^ cs.length)
    refine hmul.congr_fun (fun t _ ↦ ?_) (measurableSet_openSimplex cs.length 0 x)
    have hcard : (x : ℂ)⁻¹ ^ cs.length = ∏ _ : Fin cs.length, (x : ℂ)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change (x : ℂ)⁻¹ ^ cs.length * ∏ i : Fin cs.length, mplPosetForm (δ i) (x⁻¹ * t i) = _
    rw [hcard, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hxi : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    dsimp only [δ]
    cases hb : revBoolAt cs i
    · simp only [Bool.false_eq_true, ↓reduceIte, mplPosetForm_zero, formOfBool, invForm_apply]
      push_cast; field_simp [hxi]
    · simp only [↓reduceIte, mplPosetForm_of_ne_zero hxi, formOfBool, oneSubForm_apply]
      push_cast; field_simp [hxi]

private lemma iteratedIntegral_zero_eq_openSimplex {cs : List Bool}
    (hcs : cs = [] ∨ ∃ (h : 0 < cs.length), cs[0]'h = true) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    iteratedIntegral 0 (x : ℂ) (cs.map formOfBool) =
      ∫ t in openSimplex cs.length 0 x,
        ∏ i : Fin cs.length, formOfBool (revBoolAt cs i) (t i : ℂ) := by
  induction cs using List.reverseRecOn generalizing x with
  | nil =>
    have huniv : openSimplex ([] : List Bool).length 0 x = Set.univ := by
      ext t; simp [openSimplex, StrictAnti]
    have hemp : IsEmpty (Fin ([] : List Bool).length) :=
      ⟨fun i ↦ Nat.not_lt_zero i.1 i.2⟩
    have hpi : (Set.univ.pi fun _ : Fin ([] : List Bool).length ↦ (Set.univ : Set ℝ)) =
        Set.univ := by ext; simp
    rw [List.map_nil, iteratedIntegral_nil, huniv, setIntegral_univ]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const, ← hpi,
      MeasureTheory.volume_pi_pi, Measure.real, ENNReal.toReal_one, one_smul]
  | append_singleton cs b ih =>
    have hcs' : cs = [] ∨ ∃ (h : 0 < cs.length), cs[0]'h = true := by
      cases cs with
      | nil => exact Or.inl rfl
      | cons a rest =>
        rcases hcs with hnil | ⟨_, hh⟩
        · simp at hnil
        · exact Or.inr ⟨Nat.zero_lt_succ _, hh⟩
    have hlen_eq : cs.length + 1 = (cs ++ [b]).length := by simp
    have hF_int := integrableOn_openSimplex_congr hlen_eq 0 x
      (integrableOn_prod_formOfBool_openSimplex_zero hcs hx0 hx1)
    rw [List.map_append, List.map_singleton, iteratedIntegral_concat, ← Complex.ofReal_zero,
      pathIntStep_ofReal, intervalIntegral.integral_of_le hx0.le, integral_Ioc_eq_integral_Ioo]
    have hrew : EqOn
        (fun u : ℝ ↦
          iteratedIntegral ((0 : ℝ) : ℂ) (u : ℂ) (cs.map formOfBool) * formOfBool b (u : ℂ))
        (fun u : ℝ ↦ ∫ t in openSimplex cs.length 0 u,
          ∏ i : Fin (cs.length + 1),
            formOfBool (revBoolAt (cs ++ [b]) (i.cast hlen_eq))
              ↑((Fin.cons u t : Fin (cs.length + 1) → ℝ) i))
        (Set.Ioo 0 x) := fun u hu ↦ by
      dsimp only
      rw [Complex.ofReal_zero, ih hcs' hu.1 (hu.2.trans hx1), ← integral_mul_const]
      refine setIntegral_congr_fun (measurableSet_openSimplex cs.length 0 u) fun t _ ↦ ?_
      rw [Fin.prod_univ_succ, mul_comm]
      simp only [revBoolAt, List.reverse_append, List.reverse_singleton, List.singleton_append,
        Fin.val_cast, Fin.val_zero, List.getElem_cons_zero, Fin.cons_zero, Fin.val_succ,
        List.getElem_cons_succ, Fin.cons_succ]
    have hstep : (∫ u in Set.Ioo 0 x, ∫ t in openSimplex cs.length 0 u,
        ∏ i : Fin (cs.length + 1),
          formOfBool (revBoolAt (cs ++ [b]) (i.cast hlen_eq))
            ↑((Fin.cons u t : Fin (cs.length + 1) → ℝ) i)) =
        ∫ t in openSimplex (cs ++ [b]).length 0 x,
          ∏ i : Fin (cs ++ [b]).length, formOfBool (revBoolAt (cs ++ [b]) i) (t i : ℂ) := by
      have hprod : ∀ (u : ℝ) (t : Fin cs.length → ℝ),
          (∏ i : Fin (cs.length + 1),
            formOfBool (revBoolAt (cs ++ [b]) (i.cast hlen_eq))
              ↑((Fin.cons u t : Fin (cs.length + 1) → ℝ) i)) =
          ∏ i : Fin (cs ++ [b]).length,
            formOfBool (revBoolAt (cs ++ [b]) i)
              ↑((fun j : Fin (cs ++ [b]).length ↦
                (Fin.cons u t : Fin (cs.length + 1) → ℝ) (j.cast hlen_eq.symm)) i) := by
        intro u t
        rw [← (finCongr hlen_eq).prod_comp]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp
      simp_rw [hprod]
      rw [← integral_openSimplex_succ hF_int, setIntegral_openSimplex_congr hlen_eq.symm 0 x]
      refine setIntegral_congr_fun (measurableSet_openSimplex (cs ++ [b]).length 0 x) fun t _ ↦ ?_
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp
    rw [setIntegral_congr_fun measurableSet_Ioo hrew, hstep]

private def strictAntiHeadTailEquiv (r : ℕ) :
    {m : Fin (r + 1) → ℕ // StrictAnti m} ≃ Σ n : ℕ, {k : Fin r → Fin n // StrictAnti k} where
  toFun m := ⟨m.1 0, ⟨fun i ↦ ⟨m.1 i.succ, m.2 (Fin.succ_pos i)⟩,
    fun _ _ hij ↦ m.2 (Fin.succ_lt_succ_iff.mpr hij)⟩⟩
  invFun p := ⟨Fin.cons p.1 (fun i ↦ (p.2.1 i).val), fun i₁ i₂ ↦ by
    refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hi
    · exact (lt_irrefl _ hi).elim
    · simp
    · exact (not_lt_of_ge (Fin.zero_le _) hi).elim
    · simp only [Fin.cons_succ]; exact p.2.2 (Fin.succ_lt_succ_iff.mp hi)⟩
  left_inv _ := Subtype.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
  right_inv _ := rfl

@[simp] private lemma strictAntiHeadTailEquiv_symm_apply (r : ℕ)
    (p : Σ n : ℕ, {k : Fin r → Fin n // StrictAnti k}) :
    ((strictAntiHeadTailEquiv r).symm p).1 = Fin.cons p.1 (fun i ↦ (p.2.1 i).val) := rfl

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma tendsto_multiplePolylog_of_two_le {k₁ : ℕ} (hk₁ : 2 ≤ k₁) {rest : List ℕ}
    (hrest : ∀ c ∈ rest, 1 ≤ c) :
    Tendsto (fun x : ℝ ↦ multiplePolylog (k₁ :: rest) (x : ℂ))
      (𝓝[<] 1) (𝓝 (multipleZeta (k₁ :: rest) : ℂ)) := by
  rw [← multiplePolylog_one]
  let idx := {n : Fin (k₁ :: rest).length → ℕ // StrictAnti n}
  let f : ℝ → idx → ℂ := fun x n ↦
    (x : ℂ) ^ (n.1 0 + 1) *
      ∏ i : Fin (k₁ :: rest).length, (1 / ((n.1 i + 1 : ℂ) ^ (k₁ :: rest)[i]))
  let bound : idx → ℝ := fun n ↦
    ∏ i : Fin (k₁ :: rest).length,
      (1 / ((n.1 i + 1 : ℝ) ^ (k₁ :: List.replicate rest.length 1)[i]))
  have hbound_sum : Summable bound := by
    change Summable (fun n : {n : Fin (rest.length + 1) → ℕ // StrictAnti n} ↦ bound n)
    rw [← (strictAntiHeadTailEquiv rest.length).symm.summable_iff]
    refine (summable_sigma_of_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    refine (summable_multipleHarmonicUnit_div_pow hk₁ rest.length).congr fun N ↦ ?_
    rw [tsum_fintype, multipleHarmonicUnit_eq_sum_strictAnti, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [strictAntiHeadTailEquiv_symm_apply]
    change (∏ i, 1 / (((m.1 i : ℕ) + 1 : ℝ))) / (N + 1 : ℝ) ^ k₁ =
      ∏ i : Fin (rest.length + 1),
        1 / (((Fin.cons N (fun j ↦ (m.1 j).val) : Fin (rest.length + 1) → ℕ) i : ℝ) + 1) ^
          (k₁ :: List.replicate rest.length 1)[i.1]'(by simp [Nat.le_of_lt_succ i.2])
    rw [Fin.prod_univ_succ, div_eq_mul_inv, mul_comm]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.cons_zero, Fin.val_succ,
      List.getElem_cons_succ, List.getElem_replicate, pow_one, Fin.cons_succ, one_div]
  have hlim : Tendsto (fun x : ℝ ↦ ∑' n : idx, f x n) (𝓝[<] 1) (𝓝 (∑' n : idx, f 1 n)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum
      (fun n ↦ (by dsimp only [f]; fun_prop : Continuous fun x : ℝ ↦ f x n).continuousWithinAt) ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hx n
    dsimp only [f, bound]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.1.le, norm_prod]
    have hprod_le : (∏ i : Fin (k₁ :: rest).length,
          ‖(1 : ℂ) / ((n.1 i + 1 : ℂ) ^ (k₁ :: rest)[i])‖) ≤
        ∏ i : Fin (k₁ :: rest).length,
          (1 / ((n.1 i + 1 : ℝ) ^ (k₁ :: List.replicate rest.length 1)[i])) := by
      refine finset_prod_le_prod_nonneg Finset.univ _ _ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
      rw [norm_div, norm_one, norm_pow,
        show ((n.1 i : ℂ) + 1) = (((n.1 i : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (n.1 i)]) ?_)
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ, List.getElem_replicate]
        exact hrest rest[j] (List.getElem_mem _)
    calc x ^ (n.1 0 + 1) * ∏ i : Fin (k₁ :: rest).length,
          ‖(1 : ℂ) / ((n.1 i + 1 : ℂ) ^ (k₁ :: rest)[i])‖
        ≤ 1 * ∏ i : Fin (k₁ :: rest).length,
            (1 / ((n.1 i + 1 : ℝ) ^ (k₁ :: List.replicate rest.length 1)[i])) :=
          mul_le_mul (pow_le_one₀ hx.1.le hx.2.le) hprod_le
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  simpa only [f, multiplePolylog_cons, Complex.ofReal_one] using hlim

private lemma inv_nat_add_three_bounds (m : ℕ) :
    0 < 1 / ((m : ℝ) + 3) ∧ 1 / ((m : ℝ) + 3) < 1 / 2 := by
  have hm : (3 : ℝ) ≤ (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact ⟨by positivity, by rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith⟩

private lemma tendsto_setIntegral_openSimplex_Ioo {N : ℕ} {a b : ℕ → ℝ}
    (ha0 : ∀ m, 0 ≤ a m) (hb1 : ∀ m, b m ≤ 1)
    (halim : Tendsto a atTop (𝓝 0)) (hblim : Tendsto b atTop (𝓝 1))
    {G : (Fin N → ℝ) → ℂ} (hG : IntegrableOn G (orderPolytope (Fin N))) :
    Tendsto (fun m : ℕ ↦ ∫ t in openSimplex N (a m) (b m), G t)
      atTop (𝓝 (∫ t in orderPolytope (Fin N), G t)) := by
  have hrew : (fun m : ℕ ↦ ∫ t in openSimplex N (a m) (b m), G t) =
      fun m : ℕ ↦ ∫ t in orderPolytope (Fin N),
        (openSimplex N (a m) (b m)).indicator G t := funext fun m ↦ by
    have h1 := setIntegral_indicator (μ := volume) (s := orderPolytope (Fin N))
      (t := openSimplex N (a m) (b m)) (f := G) (measurableSet_openSimplex N _ _)
    rw [Set.inter_eq_right.mpr (openSimplex_subset_zero_one (ha0 m) (hb1 m))] at h1
    exact h1.symm
  rw [hrew]
  refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖G t‖)
    (fun m ↦ hG.aestronglyMeasurable.indicator (measurableSet_openSimplex N _ _)) hG.norm
    (fun m ↦ ae_restrict_of_forall_mem (measurableSet_orderPolytope _) fun t _ ↦ by
      by_cases h : t ∈ openSimplex N (a m) (b m)
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _)
    (ae_restrict_of_forall_mem (measurableSet_orderPolytope _) fun t ht ↦ ?_)
  rw [← openSimplex_zero_one_eq_orderPolytope] at ht
  have hlim_ev : ∀ᶠ m : ℕ in atTop, ∀ i : Fin N, a m < t i ∧ t i < b m := by
    rw [eventually_all]; intro i
    exact (halim.eventually (gt_mem_nhds (ht.1 i).1)).and
      (hblim.eventually (lt_mem_nhds (ht.1 i).2))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hlim_ev] with m hm
  exact (Set.indicator_of_mem (⟨hm, ht.2⟩ : t ∈ openSimplex N (a m) (b m)) G).symm

private lemma multipleZeta_eq_integral_orderPolytope {k : List ℕ}
    (hk : MultipleZeta.IsAdmissible k) (hne : k ≠ []) :
    (multipleZeta k : ℂ) =
      ∫ t in orderPolytope (Fin (singleMplBools k).length),
        ∏ i : Fin (singleMplBools k).length,
          formOfBool (revBoolAt (singleMplBools k) i) (t i : ℂ) := by
  rcases (isAdmissible_iff_local k).mp hk with rfl | ⟨k₁, rest, rfl, hk₁, hrest⟩
  · exact absurd rfl hne
  · have hk_adm : MultipleZeta.IsAdmissible (k₁ :: rest) :=
      (MultipleZeta.isAdmissible_cons k₁ rest).mpr ⟨hk₁, hrest⟩
    have hpos : 0 < (singleMplBools (k₁ :: rest)).length := by
      rw [singleMplBools_length hk_adm.pos]; simp only [List.sum_cons]; omega
    let x : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 3)
    have hx_mem : ∀ m : ℕ, x m ∈ Set.Ioo (0 : ℝ) 1 := fun m ↦ by
      obtain ⟨h0, hhalf⟩ := inv_nat_add_three_bounds m
      dsimp only [x]; exact ⟨by linarith, by linarith⟩
    have hx_lim : Tendsto x atTop (𝓝[<] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_const_nhds.div_atTop
              (tendsto_atTop_add_const_right _ (3 : ℝ) tendsto_natCast_atTop_atTop)))
        (Eventually.of_forall fun m ↦ (hx_mem m).2)
    have hlhs : Tendsto (fun m : ℕ ↦ multiplePolylog (k₁ :: rest) ((x m : ℝ) : ℂ))
        atTop (𝓝 (multipleZeta (k₁ :: rest) : ℂ)) :=
      (tendsto_multiplePolylog_of_two_le hk₁ hrest).comp hx_lim
    let F : (Fin (singleMplBools (k₁ :: rest)).length → ℝ) → ℂ := fun t ↦
      ∏ i : Fin (singleMplBools (k₁ :: rest)).length,
        formOfBool (revBoolAt (singleMplBools (k₁ :: rest)) i) (t i : ℂ)
    have hrew_m : ∀ m : ℕ, multiplePolylog (k₁ :: rest) ((x m : ℝ) : ℂ) =
        ∫ t in openSimplex (singleMplBools (k₁ :: rest)).length 0 (x m), F t := fun m ↦ by
      have hnorm : ‖((x m : ℝ) : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (hx_mem m).1.le]; exact (hx_mem m).2
      rw [multiplePolylog_eq_iteratedIntegral hk_adm.pos hnorm, singleMplForms_eq_map,
        iteratedIntegral_zero_eq_openSimplex
          (Or.inr ⟨hpos, singleMplBools_getElem_zero hne hpos⟩) (hx_mem m).1 (hx_mem m).2]
    rw [funext hrew_m] at hlhs
    exact tendsto_nhds_unique hlhs (tendsto_setIntegral_openSimplex_Ioo
      (fun _ ↦ le_rfl) (fun m ↦ (hx_mem m).2.le) tendsto_const_nhds
      (hx_lim.mono_right nhdsWithin_le_nhds)
      (integrableOn_prod_formOfBool_orderPolytope hk_adm hne))

/-- **Index-level MZV duality**: for every admissible composition $k$ ($k = []$ or
$k = k_1 :: \mathrm{rest}$ with $2 \le k_1$ and $\forall c \in \mathrm{rest},\, 1 \le c$),
$\zeta(k^\vee) = \zeta(k)$. -/
theorem multipleZeta_mzvDual {k : List ℕ} (hk : MultipleZeta.IsAdmissible k) :
    multipleZeta (MultipleZeta.mzvDual k) = multipleZeta k := by
  rcases eq_or_ne k [] with rfl | hne
  · rw [MultipleZeta.mzvDual_nil]
  · have hk' : MultipleZeta.IsAdmissible (MultipleZeta.mzvDual k) :=
      MultipleZeta.isAdmissible_mzvDual hk
    have hne' : MultipleZeta.mzvDual k ≠ [] := fun h0 ↦ by
      have hinv := MultipleZeta.mzvDual_mzvDual hk
      rw [h0, MultipleZeta.mzvDual_nil] at hinv
      exact hne hinv.symm
    have hlen : (singleMplBools (MultipleZeta.mzvDual k)).length = (singleMplBools k).length := by
      simpa only [List.length_reverse, List.length_map] using
        congrArg List.length (singleMplBools_mzvDual hk)
    apply Complex.ofReal_injective
    rw [multipleZeta_eq_integral_orderPolytope hk' hne',
      multipleZeta_eq_integral_orderPolytope hk hne]
    let N : ℕ := (singleMplBools k).length
    let F : (Fin N → ℝ) → ℂ := fun t ↦
      ∏ i : Fin N, formOfBool (revBoolAt (singleMplBools k) i) (t i : ℂ)
    let F' : (Fin N → ℝ) → ℂ := fun t ↦
      ∏ i : Fin N,
        formOfBool (revBoolAt (singleMplBools (mzvDual k)) (i.cast hlen.symm)) (t i : ℂ)
    have hF_int : IntegrableOn F (orderPolytope (Fin N)) :=
      integrableOn_prod_formOfBool_orderPolytope hk hne
    have hF'_int : IntegrableOn F' (orderPolytope (Fin N)) := by
      rw [← openSimplex_zero_one_eq_orderPolytope]
      have hbase := integrableOn_prod_formOfBool_orderPolytope hk' hne'
      rw [← openSimplex_zero_one_eq_orderPolytope] at hbase
      refine (integrableOn_openSimplex_congr hlen.symm 0 1 hbase).congr_fun
        (fun t _ ↦ ?_) (measurableSet_openSimplex N 0 1)
      dsimp only [F']; rw [← (finCongr hlen.symm).prod_comp]; rfl
    rw [← openSimplex_zero_one_eq_orderPolytope (singleMplBools (mzvDual k)).length,
      setIntegral_openSimplex_congr hlen.symm 0 1, openSimplex_zero_one_eq_orderPolytope]
    have hsimp' : (∫ t in orderPolytope (Fin N),
        ∏ i : Fin (singleMplBools (mzvDual k)).length,
          formOfBool (revBoolAt (singleMplBools (mzvDual k)) i)
            ((fun j ↦ t (j.cast hlen)) i : ℂ)) =
        ∫ t in orderPolytope (Fin N), F' t := by
      refine setIntegral_congr_fun (measurableSet_orderPolytope (Fin N)) fun t _ ↦ ?_
      dsimp only [F']; rw [← (finCongr hlen.symm).prod_comp]; rfl
    rw [hsimp']
    change ∫ t in orderPolytope (Fin N), F' t = ∫ t in orderPolytope (Fin N), F t
    let a : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 3)
    have ha : ∀ m : ℕ, 0 < a m ∧ a m < 1 - a m ∧ 1 - a m < 1 := fun m ↦ by
      obtain ⟨h0, hhalf⟩ := inv_nat_add_three_bounds m
      dsimp only [a]; exact ⟨h0, by linarith, by linarith⟩
    have hcont_bool : ∀ (b : Bool) (m : ℕ),
        ContinuousOn (fun u : ℝ ↦ formOfBool b (u : ℂ)) (Set.Icc (a m) (1 - a m)) := fun b m ↦ by
      cases b
      · simp only [formOfBool, invForm_def]
        exact continuousOn_const.div Complex.continuous_ofReal.continuousOn fun u hu ↦
          Complex.ofReal_ne_zero.mpr ((ha m).1.trans_le hu.1).ne'
      · simp only [formOfBool, oneSubForm_def]
        refine continuousOn_const.div
          (continuousOn_const.sub (continuousOn_const.mul Complex.continuous_ofReal.continuousOn))
          fun u hu h0 ↦ ?_
        have h1 : (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; rfl
        rw [one_mul, h1, Complex.ofReal_eq_zero] at h0; linarith [hu.2, (ha m).2.2]
    have heq_m : ∀ m : ℕ,
        (∫ t in openSimplex N (a m) (1 - a m), F' t) =
          ∫ t in openSimplex N (a m) (1 - a m), F t := fun m ↦ by
      have hrev := iteratedIntegral_reverse
        (a := (a m : ℂ)) (b := ((1 - a m : ℝ) : ℂ)) (fs := singleMplForms k) fun f hf ↦ by
        rw [singleMplForms_eq_map] at hf
        rcases List.mem_map.mp hf with ⟨b, _, rfl⟩
        have hseg : MapsTo Complex.re (segment ℝ (a m : ℂ) ((1 - a m : ℝ) : ℂ))
            (Set.Icc (a m) (1 - a m)) := by
          rw [segment_eq_image]
          rintro _ ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero]
          have hle : a m ≤ 1 - a m := (ha m).2.1.le
          exact ⟨by nlinarith, by nlinarith⟩
        refine ((hcont_bool b m).comp Complex.continuous_re.continuousOn hseg).congr fun z hz ↦ ?_
        rw [segment_eq_image] at hz
        rcases hz with ⟨θ, _, rfl⟩
        have hre : (((1 - θ) • (a m : ℂ) + θ • ((1 - a m : ℝ) : ℂ)).re : ℂ) =
            (1 - θ) • (a m : ℂ) + θ • ((1 - a m : ℝ) : ℂ) := by
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero]
          push_cast; rfl
        simp only [Function.comp_apply, hre]
      have hab_sum : (a m : ℂ) + ((1 - a m : ℝ) : ℂ) = 1 := by push_cast; ring
      have hmap_eq : ((singleMplForms k).reverse.map fun f t ↦
          f ((a m : ℂ) + ((1 - a m : ℝ) : ℂ) - t)) = singleMplForms (mzvDual k) := by
        simp only [hab_sum, singleMplForms_mzvDual hk]
      rw [hmap_eq] at hrev
      have h1 := iteratedIntegral_eq_openSimplex (ha m).2.1.le (singleMplForms k) fun f hf ↦ by
        rw [singleMplForms_eq_map] at hf
        rcases List.mem_map.mp hf with ⟨b, _, rfl⟩; exact hcont_bool b m
      have h2 := iteratedIntegral_eq_openSimplex (ha m).2.1.le (singleMplForms (mzvDual k))
        fun f hf ↦ by
          rw [singleMplForms_eq_map] at hf
          rcases List.mem_map.mp hf with ⟨b, _, rfl⟩; exact hcont_bool b m
      have hlen1 : (singleMplForms k).length = N := by simp [singleMplForms_eq_map, N]
      have hlen2 : (singleMplForms (mzvDual k)).length = N := by
        rw [singleMplForms_eq_map, List.length_map, hlen]
      rw [h1, h2, setIntegral_openSimplex_congr hlen1.symm (a m) (1 - a m),
        setIntegral_openSimplex_congr hlen2.symm (a m) (1 - a m)] at hrev
      have hrew1 : (∫ t in openSimplex N (a m) (1 - a m),
          ∏ i : Fin (singleMplForms k).length,
            ((singleMplForms k).reverse[i.1]'(by simp))
              (((fun j ↦ t (j.cast hlen1)) i : ℝ) : ℂ)) =
          ∫ t in openSimplex N (a m) (1 - a m), F t := by
        refine setIntegral_congr_fun (measurableSet_openSimplex N _ _) fun t _ ↦ ?_
        dsimp only [F]; rw [← (finCongr hlen1.symm).prod_comp]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [revSingleMplForms_getElem k _ ((finCongr hlen1.symm) i).2]
        simp [revBoolAt]
      have hrew2 : (∫ t in openSimplex N (a m) (1 - a m),
          ∏ i : Fin (singleMplForms (mzvDual k)).length,
            ((singleMplForms (mzvDual k)).reverse[i.1]'(by simp))
              (((fun j ↦ t (j.cast hlen2)) i : ℝ) : ℂ)) =
          ∫ t in openSimplex N (a m) (1 - a m), F' t := by
        refine setIntegral_congr_fun (measurableSet_openSimplex N _ _) fun t _ ↦ ?_
        dsimp only [F']; rw [← (finCongr hlen2.symm).prod_comp]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [revSingleMplForms_getElem (mzvDual k) _ ((finCongr hlen2.symm) i).2]
        simp [revBoolAt]
      rw [hrew1, hrew2] at hrev; exact hrev.symm
    have ha_lim : Tendsto a atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ (3 : ℝ) tendsto_natCast_atTop_atTop)
    have h1a_lim : Tendsto (fun m : ℕ ↦ 1 - a m) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub ha_lim
    have hlimF' := tendsto_setIntegral_openSimplex_Ioo
      (fun m ↦ (ha m).1.le) (fun m ↦ (ha m).2.2.le) ha_lim h1a_lim hF'_int
    have hlimF := tendsto_setIntegral_openSimplex_Ioo
      (fun m ↦ (ha m).1.le) (fun m ↦ (ha m).2.2.le) ha_lim h1a_lim hF_int
    simp_rw [← heq_m] at hlimF
    exact tendsto_nhds_unique hlimF' hlimF

end AnalyticDuality

/-! ### Section 4: Satoh's Duality Theorem and Concrete Witnesses -/

section SatohDualityTheorem

/-- Basis-word case of Zagier's duality theorem: for every word $w \in \mathfrak{H}^0$,
$\zeta(\tau(w)) = \zeta(w)$. -/
theorem satohZeta_tau_single_word {w : HoffmanWord} (hw : IsSatohZeroWord w) :
    satohZeta (satohTau (MonoidAlgebra.single w 1)) = satohZeta (MonoidAlgebra.single w 1) := by
  obtain ⟨k, hk, rfl⟩ := exists_isAdmissibleIndex_of_isSatohZeroWord hw
  rw [satohTau_single_satohWordOfIndex hk,
    satohZeta_wordOfIndex (MultipleZeta.isAdmissible_mzvDual hk).pos,
    satohZeta_wordOfIndex hk.pos,
    multipleZeta_mzvDual hk]

/-- Duality for classical multiple zeta values: for every $w \in \mathfrak{H}^0$,
$\zeta(\tau(w)) = \zeta(w)$. -/
theorem satohZeta_tau {w : HoffmanAlgebra} (hw : w ∈ SatohZero) :
    satohZeta (satohTau w) = satohZeta w := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single w]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single w]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hsingle : MonoidAlgebra.single u (w.coeff u) =
      w.coeff u • MonoidAlgebra.single u (1 : ℚ) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsingle, map_smul, map_smul, map_smul,
    satohZeta_tau_single_word (mem_satohZero_iff.mp hw u (Finsupp.mem_support_iff.mp hu))]

/-- Concrete dual composition: $(2, 1)^\vee = (3)$. -/
theorem mzvDual_two_one : MultipleZeta.mzvDual [2, 1] = [3] := by
  have h := MultipleZeta.mzvDual_cons_block 0 1 MultipleZeta.isAdmissible_nil
  simpa [MultipleZeta.mzvDual_nil] using h

/-- Concrete dual composition: $(3, 2)^\vee = (2, 2, 1)$. -/
theorem mzvDual_three_two : MultipleZeta.mzvDual [3, 2] = [2, 2, 1] := by
  have h2_adm : MultipleZeta.IsAdmissible [2] :=
    (MultipleZeta.isAdmissible_cons 2 []).mpr ⟨le_rfl, by simp⟩
  have h2 : MultipleZeta.mzvDual [2] = [2] := by
    simpa [MultipleZeta.mzvDual_nil] using
      MultipleZeta.mzvDual_cons_block 0 0 MultipleZeta.isAdmissible_nil
  have h := MultipleZeta.mzvDual_cons_block 1 0 h2_adm
  simpa [h2] using h

private lemma satohZ_two_mul_one_eq_single :
    satohZ 2 * satohZ 1 = MonoidAlgebra.single (satohWordOfIndex [2, 1]) 1 := by
  simp only [satohZ_def, satohX_def, satohY_def, hoffmanX_def, hoffmanY_def,
    MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.single_mul_single,
    satohWordOfIndex_cons, satohWordOfIndex_nil, mul_one, mul_assoc]

private lemma satohZ_three_eq_single :
    satohZ 3 = MonoidAlgebra.single (satohWordOfIndex [3]) 1 := by
  simp only [satohZ_def, satohX_def, satohY_def, hoffmanX_def, hoffmanY_def,
    MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.single_mul_single,
    satohWordOfIndex_cons, satohWordOfIndex_nil, mul_one]

private lemma satohZ_three_mul_two_eq_single :
    satohZ 3 * satohZ 2 = MonoidAlgebra.single (satohWordOfIndex [3, 2]) 1 := by
  simp only [satohZ_def, satohX_def, satohY_def, hoffmanX_def, hoffmanY_def,
    MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.single_mul_single,
    satohWordOfIndex_cons, satohWordOfIndex_nil, mul_one, mul_assoc]

private lemma satohZ_two_two_one_eq_single :
    satohZ 2 * satohZ 2 * satohZ 1 = MonoidAlgebra.single (satohWordOfIndex [2, 2, 1]) 1 := by
  simp only [satohZ_def, satohX_def, satohY_def, hoffmanX_def, hoffmanY_def,
    MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.single_mul_single,
    satohWordOfIndex_cons, satohWordOfIndex_nil, mul_one, mul_assoc]

/-- Concrete word duality: $\tau(z_2 z_1) = z_3$. -/
theorem satohTau_satohZ_two_mul_one : satohTau (satohZ 2 * satohZ 1) = satohZ 3 := by
  have hadm : MultipleZeta.IsAdmissible [2, 1] :=
    (MultipleZeta.isAdmissible_cons 2 [1]).mpr ⟨le_rfl, by simp⟩
  rw [satohZ_two_mul_one_eq_single, satohZ_three_eq_single,
    satohTau_single_satohWordOfIndex hadm, mzvDual_two_one]

/-- Euler's duality identity $\zeta(2, 1) = \zeta(3)$ deduced via `satohZeta_tau`. -/
theorem satohZeta_tau_z2_z1 : multipleZeta [2, 1] = multipleZeta [3] := by
  have hadm : MultipleZeta.IsAdmissible [2, 1] :=
    (MultipleZeta.isAdmissible_cons 2 [1]).mpr ⟨le_rfl, by simp⟩
  have hmem : satohZ 2 * satohZ 1 ∈ SatohZero := by
    rw [satohZ_two_mul_one_eq_single]
    exact single_mem_satohZero (isSatohZeroWord_satohWordOfIndex hadm) 1
  have h := satohZeta_tau hmem
  rw [satohTau_satohZ_two_mul_one, satohZ_two_mul_one_eq_single, satohZ_three_eq_single,
    satohZeta_wordOfIndex (by simp), satohZeta_wordOfIndex (by simp)] at h
  exact h.symm

/-- Concrete word duality: $\tau(z_3 z_2) = z_2 z_2 z_1$. -/
theorem satohTau_satohZ_three_mul_two :
    satohTau (satohZ 3 * satohZ 2) = satohZ 2 * satohZ 2 * satohZ 1 := by
  have hadm : MultipleZeta.IsAdmissible [3, 2] :=
    (MultipleZeta.isAdmissible_cons 3 [2]).mpr ⟨by omega, by simp⟩
  rw [satohZ_three_mul_two_eq_single, satohZ_two_two_one_eq_single,
    satohTau_single_satohWordOfIndex hadm, mzvDual_three_two]

/-- Weight-$5$ MZV duality identity $\zeta(3, 2) = \zeta(2, 2, 1)$ deduced via `satohZeta_tau`. -/
theorem satohZeta_tau_z3_z2 : multipleZeta [3, 2] = multipleZeta [2, 2, 1] := by
  have hadm : MultipleZeta.IsAdmissible [3, 2] :=
    (MultipleZeta.isAdmissible_cons 3 [2]).mpr ⟨by omega, by simp⟩
  have hmem : satohZ 3 * satohZ 2 ∈ SatohZero := by
    rw [satohZ_three_mul_two_eq_single]
    exact single_mem_satohZero (isSatohZeroWord_satohWordOfIndex hadm) 1
  have h := satohZeta_tau hmem
  rw [satohTau_satohZ_three_mul_two, satohZ_three_mul_two_eq_single, satohZ_two_two_one_eq_single,
    satohZeta_wordOfIndex (by simp), satohZeta_wordOfIndex (by simp)] at h
  exact h.symm

end SatohDualityTheorem

end Papers.arxiv_2303_12386
