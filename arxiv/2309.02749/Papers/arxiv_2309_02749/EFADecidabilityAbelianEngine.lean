module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2309_02749.EFAAbelianFlow
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 6b): Mixed-Radix Torsion Arithmetic and Primitive-Recursive Zero-Weight Walks

Combinatorial and primitive-recursive decision engine for existence of zero-weight walks in
`ℤ^r`-weighted digraphs and mixed-radix finite-torsion arithmetic, supporting the decidability
theorem (`main.tex:437-439`) for EFAs over finitely generated abelian groups in Section 4 of
Victor Mitrana and Mihaela Păun, *"On the Degree of Extension of Some Models Defining Non-Regular
Languages"* (`arXiv:2309.02749`).

## Main definitions

* `Papers.arxiv_2309_02749.decodeSigned`, `zCoordPos`, `zCoordNeg`, `zCoord`: signed-integer
  representation via `Bool × ℕ` and nonnegative positive/negative parts.
* `Papers.arxiv_2309_02749.torsionProd`, `torsionAdd`, `decTorsionCoord`: mixed-radix
  encoding and group addition on `∏ j, ZMod (mods[j] + 1)`.
* `Papers.arxiv_2309_02749.hasZeroWeightWalk`: primitive-recursive decision procedure for
  existence of a `0`-weight walk in a `ℤ^r`-weighted digraph.

## Main results

* `torsionAdd_lt`, `decTorsionCoord_torsionAdd`, `decTorsionCoord_inj`, `primrec_torsionAdd`:
  exactness and primitive recursiveness of mixed-radix torsion arithmetic.
* `hasZeroWeightWalk_eq_true_iff`, `primrec_hasZeroWeightWalk`: semantic completeness, soundness,
  and primitive recursiveness of zero-weight walk decidability via `exists_edgeWalk_counts_iff`
  and `exists_bounded_nat_sol`.
-/

public section

namespace Papers.arxiv_2309_02749

/-! ### Signed integer coordinates via `Bool × ℕ` -/

/-- Decode `(false, n) ↦ n` and `(true, n) ↦ -(n + 1)` as an integer. -/
@[expose] def decodeSigned (s : Bool × ℕ) : ℤ :=
  if s.1 then -((s.2 + 1 : ℕ) : ℤ) else (s.2 : ℤ)

/-- Encode any integer `z` into `Bool × ℕ` inverting `decodeSigned`. -/
@[expose] def encodeSigned (z : ℤ) : Bool × ℕ :=
  if z < 0 then (true, (-z - 1).toNat) else (false, z.toNat)

/-- `decodeSigned` inverts `encodeSigned`. -/
theorem decodeSigned_encodeSigned (z : ℤ) : decodeSigned (encodeSigned z) = z := by
  by_cases h : z < 0
  · simp only [decodeSigned, encodeSigned, h, ↓reduceIte]; omega
  · simp only [decodeSigned, encodeSigned, h, ↓reduceIte, Bool.false_eq_true]; omega

/-- Positive part of coordinate `k` of a signed-integer list `zv`. -/
@[expose] def zCoordPos (zv : List (Bool × ℕ)) (k : ℕ) : ℕ :=
  match zv[k]? with
  | some (false, n) => n
  | _ => 0

/-- Negative part of coordinate `k` of a signed-integer list `zv`. -/
@[expose] def zCoordNeg (zv : List (Bool × ℕ)) (k : ℕ) : ℕ :=
  match zv[k]? with
  | some (true, n) => n + 1
  | _ => 0

/-- Integer value of coordinate `k` of a signed-integer list `zv`. -/
@[expose] def zCoord (zv : List (Bool × ℕ)) (k : ℕ) : ℤ :=
  match zv[k]? with
  | none => 0
  | some s => decodeSigned s

/-- Coordinate lookup formula for `zCoord`. -/
theorem zCoord_eq (zv : List (Bool × ℕ)) (k : ℕ) :
    zCoord zv k = match zv[k]? with | none => 0 | some s => decodeSigned s := rfl

/-- `zCoord zv k` equals `(zCoordPos zv k : ℤ) - (zCoordNeg zv k : ℤ)`. -/
theorem zCoord_eq_sub (zv : List (Bool × ℕ)) (k : ℕ) :
    zCoord zv k = (zCoordPos zv k : ℤ) - (zCoordNeg zv k : ℤ) := by
  unfold zCoord zCoordPos zCoordNeg decodeSigned
  cases h : zv[k]? with
  | none => simp
  | some s => rcases s with ⟨b, n⟩; cases b <;> simp

/-- Absolute value bound `|(zCoord zv k)| ≤ zCoordPos zv k + zCoordNeg zv k`. -/
theorem zCoord_natAbs_le (zv : List (Bool × ℕ)) (k : ℕ) :
    (zCoord zv k).natAbs ≤ zCoordPos zv k + zCoordNeg zv k := by
  rw [zCoord_eq_sub]
  have := Int.natAbs_sub_le (zCoordPos zv k : ℤ) (zCoordNeg zv k : ℤ)
  simpa using this

private lemma primrec_list_nat_sum : Primrec (List.sum : List ℕ → ℕ) :=
  Primrec.list_sum_of_add Primrec.nat_add

/-- `List.all` with a `Bool`-valued predicate is primitive recursive. -/
theorem primrec_list_all_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).all (p a) :=
  (Primrec.list_foldr hf (.const true)
    (Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a ↦ by
      induction f a <;> simp [*]

/-- `List.any` with a `Bool`-valued predicate is primitive recursive. -/
theorem primrec_list_any_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).any (p a) :=
  (Primrec.list_foldr hf (.const false)
    (Primrec.or.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a ↦ by
      induction f a <;> simp [*]

/-- `List.filter` with a `Bool`-valued predicate is primitive recursive. -/
theorem primrec_list_filter_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).filter (p a) :=
  (Primrec.list_foldr hf (.const [])
    (Primrec.cond (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a ↦ by
      induction f a with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.foldr_cons, List.filter_cons, ih]
        cases p a x <;> rfl

/-- `List.filterMap` is primitive recursive. -/
theorem primrec_list_filterMap {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → β → Option γ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a ↦ (f a).filterMap (g a) := by
  have hstep := Primrec.option_casesOn
    (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)
    (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂
  exact (Primrec.list_foldr hf (.const []) hstep.to₂).of_eq fun a ↦ by
    induction f a with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldr_cons, List.filterMap_cons, ih]
      cases g a x <;> rfl

/-- `zCoordPos` is primitive recursive. -/
theorem primrec_zCoordPos : Primrec₂ zCoordPos := by
  have h1 := Primrec.option_casesOn (α := List (Bool × ℕ) × ℕ)
    (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (.const 0)
    (Primrec.cond (Primrec.fst.comp Primrec.snd) (.const 0)
      (Primrec.snd.comp Primrec.snd)).to₂
  exact h1.to₂.of_eq fun zv k ↦ by
    unfold zCoordPos; cases zv[k]? with
    | none => rfl
    | some s => rcases s with ⟨b, n⟩; cases b <;> rfl

/-- `zCoordNeg` is primitive recursive. -/
theorem primrec_zCoordNeg : Primrec₂ zCoordNeg := by
  have h1 := Primrec.option_casesOn (α := List (Bool × ℕ) × ℕ)
    (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (.const 0)
    (Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)) (.const 0)).to₂
  exact h1.to₂.of_eq fun zv k ↦ by
    unfold zCoordNeg; cases zv[k]? with
    | none => rfl
    | some s => rcases s with ⟨b, n⟩; cases b <;> rfl

/-! ### Base-`b` encoding/decoding of bounded `ℕ`-tuples -/

private lemma nat_base_encode_lt {b : ℕ} (hb : 0 < b) :
    ∀ {k : ℕ} (y : Fin k → ℕ), (∀ j, y j < b) → ∑ j : Fin k, y j * b ^ j.val < b ^ k := by
  intro k
  induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    intro y hy
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun j : Fin k ↦ y j.castSucc) (fun j ↦ hy j.castSucc)
    have h2 : y (Fin.last k) ≤ b - 1 := Nat.le_sub_one_of_lt (hy (Fin.last k))
    have h3 : y (Fin.last k) * b ^ k ≤ (b - 1) * b ^ k := Nat.mul_le_mul_right _ h2
    have h4 : (b - 1) * b ^ k + b ^ k = b ^ (k + 1) := by
      rw [pow_succ', ← Nat.add_one_mul, Nat.sub_add_cancel hb]
    simp only [Fin.val_castSucc, Fin.val_last] at h1 ⊢
    omega

private lemma nat_base_decode {b : ℕ} (hb : 0 < b) :
    ∀ {k : ℕ} (y : Fin k → ℕ), (∀ j, y j < b) →
      ∀ j : Fin k, ((∑ i : Fin k, y i * b ^ i.val) / b ^ j.val) % b = y j := by
  intro k
  induction k with
  | zero => intro _ _ j; exact Fin.elim0 j
  | succ k ih =>
    intro y hy j
    have hsplit : ∑ i : Fin (k + 1), y i * b ^ i.val =
        y 0 + b * ∑ i : Fin k, y i.succ * b ^ i.val := by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, pow_succ']; ring
    rw [hsplit]
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp only [Fin.val_zero, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hy 0)]
    · rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : (y 0 + b * ∑ i : Fin k, y i.succ * b ^ i.val) / b =
          ∑ i : Fin k, y i.succ * b ^ i.val := by
        rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hy 0), zero_add]
      rw [hdiv]
      exact ih (fun i ↦ y i.succ) (fun i ↦ hy i.succ) j'

/-! ### Mixed-radix torsion product `∏ j, ZMod (mods[j] + 1)` -/

/-- Total size `∏ d ∈ mods, (d + 1)` of the finite torsion group. -/
@[expose] def torsionProd (mods : List ℕ) : ℕ :=
  mods.foldr (fun d acc ↦ (d + 1) * acc) 1

/-- `torsionProd mods` is always strictly positive. -/
theorem torsionProd_pos (mods : List ℕ) : 0 < torsionProd mods := by
  induction mods with
  | nil => decide
  | cons d ds ih => exact Nat.mul_pos (Nat.succ_pos d) ih

private lemma torsionProd_append (l₁ l₂ : List ℕ) :
    torsionProd (l₁ ++ l₂) = torsionProd l₁ * torsionProd l₂ := by
  induction l₁ with
  | nil => simp [torsionProd]
  | cons d ds ih =>
    simp only [List.cons_append, torsionProd, List.foldr_cons] at ih ⊢; rw [ih]; ring

/-- Mixed-radix stride `∏_{i < j} (mods[i] + 1)` for coordinate `j`. -/
@[expose] def torsionStride (mods : List ℕ) (j : ℕ) : ℕ :=
  torsionProd (mods.take j)

/-- Mixed-radix group addition `s + tv` on `ℕ < torsionProd mods`. -/
@[expose] def torsionAdd (mods : List ℕ) (s : ℕ) (tv : List ℕ) : ℕ :=
  ((List.range mods.length).map fun j ↦
    let modJ := (mods[j]?.getD 0) + 1
    let stride := torsionStride mods j
    (((s / stride) % modJ + tv[j]?.getD 0) % modJ) * stride).sum

/-- Recursive form of mixed-radix group addition (used in inductive proofs). -/
private def torsionAddRec : List ℕ → ℕ → List ℕ → ℕ
  | [], _, _ => 0
  | d :: ds, s, tv =>
    ((s % (d + 1) + tv.headD 0) % (d + 1)) + (d + 1) * torsionAddRec ds (s / (d + 1)) tv.tail

private lemma torsionAdd_eq_rec (mods : List ℕ) :
    ∀ (s : ℕ) (tv : List ℕ), torsionAdd mods s tv = torsionAddRec mods s tv := by
  induction mods with
  | nil => intro _ _; rfl
  | cons d ds ih =>
    intro s tv
    unfold torsionAdd torsionAddRec
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    dsimp only
    have h0 : torsionStride (d :: ds) 0 = 1 := rfl
    have htv0 : tv[0]?.getD 0 = tv.headD 0 := by cases tv <;> rfl
    rw [h0, htv0, Nat.div_one, Nat.mul_one]
    simp only [List.getElem?_cons_zero, Option.getD_some]
    congr 1
    have htail : (List.range ds.length).map (fun x ↦
        ((s / torsionStride (d :: ds) (x + 1)) % ((d :: ds)[x + 1]?.getD 0 + 1) +
          tv[x + 1]?.getD 0) % ((d :: ds)[x + 1]?.getD 0 + 1) *
          torsionStride (d :: ds) (x + 1)) =
        ((List.range ds.length).map (fun x ↦
          (((s / (d + 1)) / torsionStride ds x) % (ds[x]?.getD 0 + 1) +
            tv.tail[x]?.getD 0) % (ds[x]?.getD 0 + 1) * torsionStride ds x)).map
          (fun v ↦ (d + 1) * v) := by
      rw [List.map_map]
      refine List.map_congr_left fun x _ ↦ ?_
      have hstr : torsionStride (d :: ds) (x + 1) = (d + 1) * torsionStride ds x := by
        simp [torsionStride, torsionProd]
      have htv : tv[x + 1]?.getD 0 = tv.tail[x]?.getD 0 := by cases tv <;> simp
      rw [hstr, htv, ← Nat.div_div_eq_div_mul, List.getElem?_cons_succ]
      simp only [Function.comp_apply]
      ring
    have hsum_mul : ∀ (c : ℕ) (l : List ℕ), (l.map (c * ·)).sum = c * l.sum := by
      intro c l; induction l with
      | nil => simp
      | cons a as ihl => simp [ihl, Nat.mul_add]
    simp only [Function.comp_def, htail, hsum_mul, ← ih (s / (d + 1)) tv.tail, torsionAdd]

/-- `torsionAdd mods s tv < torsionProd mods`. -/
theorem torsionAdd_lt (mods : List ℕ) (s : ℕ) (tv : List ℕ) :
    torsionAdd mods s tv < torsionProd mods := by
  rw [torsionAdd_eq_rec]
  induction mods generalizing s tv with
  | nil => exact Nat.zero_lt_one
  | cons d ds ih =>
    change ((s % (d + 1) + tv.headD 0) % (d + 1)) +
        (d + 1) * torsionAddRec ds (s / (d + 1)) tv.tail < (d + 1) * torsionProd ds
    have h1 : (s % (d + 1) + tv.headD 0) % (d + 1) < d + 1 := Nat.mod_lt _ (Nat.succ_pos d)
    have h2 : torsionAddRec ds (s / (d + 1)) tv.tail < torsionProd ds := ih _ _
    have h3 : (d + 1) * torsionAddRec ds (s / (d + 1)) tv.tail + (d + 1) ≤
        (d + 1) * torsionProd ds := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left (d + 1) h2
    omega

/-- Decode coordinate `j` of a mixed-radix torsion state `s : ℕ`. -/
@[expose] def decTorsionCoord (mods : List ℕ) (s : ℕ) (j : Fin mods.length) :
    ZMod (mods[j.val] + 1) :=
  (((s / torsionStride mods j.val) % (mods[j.val] + 1) : ℕ) : ZMod (mods[j.val] + 1))

/-- Zero decodes to `0` in every torsion coordinate. -/
theorem decTorsionCoord_zero (mods : List ℕ) (j : Fin mods.length) :
    decTorsionCoord mods 0 j = 0 := by
  simp [decTorsionCoord]

/-- `torsionAdd` implements coordinatewise addition in `∏ j, ZMod (mods[j] + 1)`. -/
theorem decTorsionCoord_torsionAdd (mods : List ℕ) (s : ℕ) (tv : List ℕ)
    (j : Fin mods.length) :
    decTorsionCoord mods (torsionAdd mods s tv) j =
      decTorsionCoord mods s j + ((tv[j.val]?.getD 0 : ℕ) : ZMod (mods[j.val] + 1)) := by
  rw [torsionAdd_eq_rec]
  induction mods generalizing s tv with
  | nil => exact Fin.elim0 j
  | cons d ds ih =>
    rcases j with ⟨jv, hjv⟩
    cases jv with
    | zero =>
      simp only [decTorsionCoord, torsionAddRec, List.getElem_cons_zero]
      have hstr0 : torsionStride (d :: ds) 0 = 1 := rfl
      have htv0 : tv[0]?.getD 0 = tv.headD 0 := by cases tv <;> rfl
      rw [hstr0, htv0, Nat.div_one, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_mod]
      rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod]
    | succ k =>
      have hk : k < ds.length := by simp at hjv; omega
      have hstr : torsionStride (d :: ds) (k + 1) = (d + 1) * torsionStride ds k := by
        simp [torsionStride, torsionProd]
      have hdiv : (((s % (d + 1) + tv.headD 0) % (d + 1)) +
          (d + 1) * torsionAddRec ds (s / (d + 1)) tv.tail) / (d + 1) =
          torsionAddRec ds (s / (d + 1)) tv.tail := by
        rw [Nat.add_mul_div_left _ _ (Nat.succ_pos d),
          Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.succ_pos d)), zero_add]
      have htv : tv.tail[k]?.getD 0 = tv[k + 1]?.getD 0 := by cases tv <;> simp
      have hih := ih (s / (d + 1)) tv.tail ⟨k, hk⟩
      simp only [decTorsionCoord, torsionAddRec, List.getElem_cons_succ, hstr,
        ← Nat.div_div_eq_div_mul, hdiv, htv] at hih ⊢
      exact hih

/-- Mixed-radix decoding is injective on `< torsionProd mods`. -/
theorem decTorsionCoord_inj (mods : List ℕ) {s₁ s₂ : ℕ}
    (hs₁ : s₁ < torsionProd mods) (hs₂ : s₂ < torsionProd mods)
    (heq : ∀ j : Fin mods.length, decTorsionCoord mods s₁ j = decTorsionCoord mods s₂ j) :
    s₁ = s₂ := by
  induction mods generalizing s₁ s₂ with
  | nil =>
    simp only [torsionProd, List.foldr_nil] at hs₁ hs₂; omega
  | cons d ds ih =>
    change s₁ < (d + 1) * torsionProd ds at hs₁
    change s₂ < (d + 1) * torsionProd ds at hs₂
    have h0 := heq ⟨0, Nat.succ_pos _⟩
    simp only [decTorsionCoord, List.getElem_cons_zero] at h0
    have hstr0 : torsionStride (d :: ds) 0 = 1 := rfl
    rw [hstr0, Nat.div_one, Nat.div_one] at h0
    have hmod : s₁ % (d + 1) = s₂ % (d + 1) := by
      have hv := congrArg ZMod.val h0
      simp only [ZMod.val_natCast, Nat.mod_mod] at hv
      exact hv
    have hd₁ : s₁ / (d + 1) < torsionProd ds :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos d)).mpr (by rw [Nat.mul_comm]; exact hs₁)
    have hd₂ : s₂ / (d + 1) < torsionProd ds :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos d)).mpr (by rw [Nat.mul_comm]; exact hs₂)
    have hdiv : s₁ / (d + 1) = s₂ / (d + 1) := by
      refine ih hd₁ hd₂ fun j' ↦ ?_
      have hj := heq ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
      have hstr : torsionStride (d :: ds) (j'.val + 1) = (d + 1) * torsionStride ds j'.val := by
        simp [torsionStride, torsionProd]
      simpa only [decTorsionCoord, List.getElem_cons_succ, hstr, ← Nat.div_div_eq_div_mul] using hj
    rw [← Nat.div_add_mod s₁ (d + 1), ← Nat.div_add_mod s₂ (d + 1), hdiv, hmod]

/-- `torsionProd` is primitive recursive. -/
theorem primrec_torsionProd : Primrec torsionProd :=
  Primrec.list_foldr Primrec.id (.const 1)
    (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

/-- `torsionStride` is primitive recursive. -/
theorem primrec_torsionStride : Primrec₂ torsionStride :=
  (primrec_torsionProd.comp (Primrec.list_take.comp Primrec.snd Primrec.fst)).to₂

private lemma primrec_option_getD0 : Primrec (fun o : Option ℕ ↦ o.getD 0) :=
  (Primrec.option_casesOn Primrec.id (.const 0) Primrec.snd.to₂).of_eq fun o ↦ by cases o <;> rfl

/-- `torsionAdd` is primitive recursive. -/
theorem primrec_torsionAdd :
    Primrec (fun p : (List ℕ × ℕ) × List ℕ ↦ torsionAdd p.1.1 p.1.2 p.2) := by
  have hmodJ : Primrec₂ fun (p : (List ℕ × ℕ) × List ℕ) (j : ℕ) ↦ (p.1.1[j]?.getD 0) + 1 :=
    (Primrec.succ.comp (primrec_option_getD0.comp
      (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        Primrec.snd))).to₂
  have hstr : Primrec₂ fun (p : (List ℕ × ℕ) × List ℕ) (j : ℕ) ↦ torsionStride p.1.1 j :=
    (primrec_torsionStride.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂
  have htv : Primrec₂ fun (p : (List ℕ × ℕ) × List ℕ) (j : ℕ) ↦ p.2[j]?.getD 0 :=
    (primrec_option_getD0.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
  have hterm : Primrec₂ fun (p : (List ℕ × ℕ) × List ℕ) (j : ℕ) ↦
      (((p.1.2 / torsionStride p.1.1 j) % ((p.1.1[j]?.getD 0) + 1) + p.2[j]?.getD 0) %
        ((p.1.1[j]?.getD 0) + 1)) * torsionStride p.1.1 j :=
    (Primrec.nat_mul.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_add.comp
          (Primrec.nat_mod.comp
            (Primrec.nat_div.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) hstr) hmodJ)
          htv)
        hmodJ)
      hstr).to₂
  exact primrec_list_nat_sum.comp
    (Primrec.list_map
      (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))) hterm)

/-! ### Primitive-recursive zero-weight walk decision procedure -/

/-- Weighted digraph edge `(src, dst, zVec)`. -/
abbrev ZEdge := ℕ × ℕ × List (Bool × ℕ)

/-- Maximum coordinate weight bound across `H` and coordinates `< r`. -/
@[expose] def maxEdgeWeight (H : List ZEdge) (r : ℕ) : ℕ :=
  H.foldr (fun e acc ↦
    ((List.range r).foldr (fun k m ↦ max (zCoordPos e.2.2 k + zCoordNeg e.2.2 k) m) acc)) 0

private lemma maxEdgeWeight_ge {H : List ZEdge} {r : ℕ} {e : ZEdge} (he : e ∈ H) {k : ℕ}
    (hk : k < r) : zCoordPos e.2.2 k + zCoordNeg e.2.2 k ≤ maxEdgeWeight H r := by
  have hfold_mono : ∀ (l : List ℕ) (f : ℕ → ℕ) (a b : ℕ), a ≤ b →
      l.foldr (fun x m ↦ max (f x) m) a ≤ l.foldr (fun x m ↦ max (f x) m) b := by
    intro l f a b hab
    induction l with
    | nil => exact hab
    | cons x xs ih => exact max_le_max_left _ ih
  have hfold_ge_init : ∀ (l : List ℕ) (f : ℕ → ℕ) (a : ℕ),
      a ≤ l.foldr (fun x m ↦ max (f x) m) a := by
    intro l f a
    induction l with
    | nil => exact le_rfl
    | cons x xs ih => exact le_trans ih (le_max_right _ _)
  have hfold_ge_mem : ∀ (l : List ℕ) (f : ℕ → ℕ) (a x : ℕ), x ∈ l →
      f x ≤ l.foldr (fun y m ↦ max (f y) m) a := by
    intro l f a x hx
    induction l with
    | nil => cases hx
    | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_max_left _ _
      · exact le_trans (ih hx') (le_max_right _ _)
  induction H with
  | nil => cases he
  | cons hd tl ih =>
    simp only [maxEdgeWeight, List.foldr_cons]
    rcases List.mem_cons.mp he with rfl | he'
    · exact hfold_ge_mem (List.range r) (fun k ↦ zCoordPos e.2.2 k + zCoordNeg e.2.2 k) _ k
        (List.mem_range.mpr hk)
    · exact le_trans (ih he') (hfold_ge_init _ _ _)

/-- Extract the active edge sublist selected by bitmask `mask`. -/
@[expose] def selectMaskEdges (edges : List ZEdge) (mask : ℕ) : List ZEdge :=
  ((List.range edges.length).filter fun i ↦ (mask / 2 ^ i) % 2 == 1).filterMap fun i ↦ edges[i]?

/-- Check whether `code` encodes a base-`base` tuple `y` (giving multiplicities `1 + y_j`) that
satisfies Kirchhoff balance from `st0` to `qf` on vertices `< V` and zero `ℤ^r`-weight sum. -/
@[expose] def checkWalkCode (V r st0 qf : ℕ) (H : List ZEdge) (base code : ℕ) : Bool :=
  let hLen := H.length
  let mult : ℕ → ℕ := fun j ↦ 1 + (code / base ^ j) % base
  let kirchOk := (List.range V).all fun v ↦
    let outSum := ((List.range hLen).map fun j ↦
      match H[j]? with
      | some e => if e.1 == v then mult j else 0
      | none => 0).sum
    let inSum := ((List.range hLen).map fun j ↦
      match H[j]? with
      | some e => if e.2.1 == v then mult j else 0
      | none => 0).sum
    (outSum + if v == qf then 1 else 0) == (inSum + if v == st0 then 1 else 0)
  let weightOk := (List.range r).all fun k ↦
    let posSum := ((List.range hLen).map fun j ↦
      match H[j]? with
      | some e => zCoordPos e.2.2 k * mult j
      | none => 0).sum
    let negSum := ((List.range hLen).map fun j ↦
      match H[j]? with
      | some e => zCoordNeg e.2.2 k * mult j
      | none => 0).sum
    posSum == negSum
  kirchOk && weightOk

/-- Check whether active edge subset `H` admits a reachable `0`-weight walk from `st0` to `qf`. -/
@[expose] def checkActiveSubset (V r st0 qf : ℕ) (H : List ZEdge) : Bool :=
  let reach := listReachable (H.map fun e ↦ (e.1, e.2.1)) [st0] V
  let reachOk := H.all fun e ↦ reach.contains e.1
  if !reachOk then false
  else
    let W := 1 + maxEdgeWeight H r
    let B := 1 + H.length * W
    let base := linSysBound (V + r) W B H.length + 1
    (List.range (base ^ H.length)).any fun code ↦ checkWalkCode V r st0 qf H base code

/-- Primitive-recursive decider for existence of a `0`-weight walk from `st0` to some `qf ∈ acc`
in a `ℤ^r`-weighted digraph `(V, r, st0, acc, edges)`. -/
@[expose] def hasZeroWeightWalk (V r st0 : ℕ) (acc : List ℕ) (edges : List ZEdge) : Bool :=
  (acc.filter (· < V)).any fun qf ↦
    (st0 == qf) ||
    ((List.range (2 ^ edges.length)).filter (0 < ·)).any fun mask ↦
      checkActiveSubset V r st0 qf (selectMaskEdges edges mask)

/-! ### Semantic correctness of `hasZeroWeightWalk` -/

private lemma filterMap_getElem_eq_pmap (edges : List ZEdge) (l : List ℕ)
    (hlt : ∀ i ∈ l, i < edges.length) :
    l.filterMap (fun i ↦ edges[i]?) =
      l.pmap (fun i (hi : i < edges.length) ↦ edges[i]'hi) hlt := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha : a < edges.length := hlt a List.mem_cons_self
    simp only [List.filterMap_cons, List.pmap, List.getElem?_eq_getElem ha]
    congr 1
    exact ih fun i hi ↦ hlt i (List.mem_cons_of_mem a hi)

private lemma sum_map_range_eq_fin_sum {n : ℕ} (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ j : Fin n, g j.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Fin.sum_univ_castSucc]
    simp

private lemma selectMaskEdges_props (edges : List ZEdge) (mask : ℕ) :
    let idxs := (List.range edges.length).filter fun i ↦ (mask / 2 ^ i) % 2 == 1
    (selectMaskEdges edges mask).length = idxs.length ∧
    (∀ j : Fin idxs.length, idxs[j.val] < edges.length) ∧
    (∀ j₁ j₂ : Fin idxs.length, idxs[j₁.val] = idxs[j₂.val] → j₁ = j₂) ∧
    (∀ j : Fin (selectMaskEdges edges mask).length,
      ∃ hlt : j.val < idxs.length,
        ∃ hlt2 : idxs[j.val]'hlt < edges.length,
          (selectMaskEdges edges mask)[j.val] = edges[idxs[j.val]'hlt]'hlt2) := by
  intro idxs
  have hlt_all : ∀ i ∈ idxs, i < edges.length := fun i hi ↦
    List.mem_range.mp (List.mem_filter.mp hi).1
  have hnodup : idxs.Nodup := List.Nodup.filter _ List.nodup_range
  have hfm : selectMaskEdges edges mask =
      idxs.pmap (fun i (hi : i < edges.length) ↦ edges[i]'hi) hlt_all :=
    filterMap_getElem_eq_pmap edges idxs hlt_all
  have hlen : (selectMaskEdges edges mask).length = idxs.length := by rw [hfm, List.length_pmap]
  refine ⟨hlen,
    fun j ↦ hlt_all _ (List.getElem_mem j.isLt),
    fun j₁ j₂ heq ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq),
    fun j ↦ ?_⟩
  have hj1 : j.val < idxs.length := hlen ▸ j.isLt
  have hj2 : idxs[j.val]'hj1 < edges.length := hlt_all _ (List.getElem_mem hj1)
  refine ⟨hj1, hj2, ?_⟩
  simp only [hfm, List.getElem_pmap]

private lemma activeEdgePairs_eq_selectMask (edges : List ZEdge) (mask : ℕ)
    (x : Fin edges.length → ℕ)
    (hpos : ∀ i : Fin edges.length, 0 < x i ↔ (mask / 2 ^ i.val) % 2 == 1) :
    activeEdgePairs edges x = (selectMaskEdges edges mask).map fun e ↦ (e.1, e.2.1) := by
  have hfm : ∀ (l : List (Fin edges.length)),
      l.filterMap (fun i ↦ if 0 < x i then some ((edges[i.val]'i.isLt).1,
        (edges[i.val]'i.isLt).2.1) else none) =
      ((l.map Fin.val).filter (fun i ↦ (mask / 2 ^ i) % 2 == 1)).filterMap
        (fun i ↦ (edges[i]?).map fun e ↦ (e.1, e.2.1)) := by
    intro l
    induction l with
    | nil => rfl
    | cons i is ih =>
      simp only [List.filterMap_cons, List.map_cons, List.filter_cons]
      by_cases hxi : 0 < x i
      · have hm : ((mask / 2 ^ i.val) % 2 == 1) = true := (hpos i).mp hxi
        simp only [hxi, ↓reduceIte, hm, List.filterMap_cons, List.getElem?_eq_getElem i.isLt,
          Option.map_some, ih]
      · have hm : ((mask / 2 ^ i.val) % 2 == 1) = false := by
          rw [Bool.eq_false_iff]; intro h; exact hxi ((hpos i).mpr h)
        simp only [hxi, ↓reduceIte, hm, Bool.false_eq_true, ih]
  have hfin : (List.finRange edges.length).map Fin.val = List.range edges.length := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂; simp
  have hmap_fm : ∀ (l : List ℕ),
      (l.filterMap fun i ↦ edges[i]?).map (fun e ↦ (e.1, e.2.1)) =
      l.filterMap fun i ↦ (edges[i]?).map fun e ↦ (e.1, e.2.1) := by
    intro l; induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filterMap_cons]
      cases edges[a]? <;> simp [ih]
  rw [activeEdgePairs_eq]
  unfold selectMaskEdges
  rw [hfm, hfin, hmap_fm]

/-- Semantic correctness of `hasZeroWeightWalk`: returns `true` iff there exists a walk from `st0`
to some `qf ∈ acc` whose edge `ℤ^r`-weights sum to `0` in every coordinate `< r`. -/
theorem hasZeroWeightWalk_eq_true_iff (V r st0 : ℕ) (acc : List ℕ) (edges : List ZEdge)
    (hedges : ∀ e ∈ edges, e.1 < V ∧ e.2.1 < V) (hst0 : st0 < V)
    (hacc : ∀ qf ∈ acc, qf < V) :
    hasZeroWeightWalk V r st0 acc edges = true ↔
      ∃ qf ∈ acc, ∃ is : List (Fin edges.length),
        EdgeWalk edges st0 qf is ∧
        ∀ k : Fin r, (is.map fun i ↦ zCoord (edges[i.val]'i.isLt).2.2 k.val).sum = 0 := by
  have hsum_count : ∀ (is : List (Fin edges.length)) (k : ℕ),
      (is.map fun i ↦ zCoord (edges[i.val]'i.isLt).2.2 k).sum =
      ∑ i : Fin edges.length, (is.count i : ℤ) * zCoord (edges[i.val]'i.isLt).2.2 k := by
    intro is k
    induction is with
    | nil => simp
    | cons i₀ rest ih =>
      rw [List.map_cons, List.sum_cons, ih]
      have hcnt : ∀ i : Fin edges.length,
          ((i₀ :: rest).count i : ℤ) = (if i = i₀ then 1 else 0) + (rest.count i : ℤ) := by
        intro i; rw [List.count_cons]
        by_cases h : i = i₀
        · subst h; simp; ring
        · have hne : (i₀ == i) = false := beq_false_of_ne (Ne.symm h)
          simp [h, hne]
      simp_rw [hcnt, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ i₀) h
  constructor
  · intro h
    simp only [hasZeroWeightWalk, List.any_eq_true, List.mem_filter, decide_eq_true_eq,
      Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨qf, ⟨hqf_acc, hqf_lt⟩, rfl | hmask⟩
    · exact ⟨st0, hqf_acc, [], .nil st0, fun _ ↦ rfl⟩
    · rcases hmask with ⟨mask, ⟨hmask_lt, hmask_pos⟩, hchk⟩
      simp only [List.mem_range] at hmask_lt
      let H := selectMaskEdges edges mask
      let idxs := (List.range edges.length).filter fun i ↦ (mask / 2 ^ i) % 2 == 1
      rcases selectMaskEdges_props edges mask with ⟨hH_len, hidx_lt, hidx_inj, hH_get⟩
      have hH_len' : H.length = idxs.length := hH_len
      simp only [checkActiveSubset] at hchk
      split_ifs at hchk with hreach_not
      have hreachOk : ∀ e ∈ H, e.1 ∈ listReachable (H.map fun e ↦ (e.1, e.2.1)) [st0] V := by
        have hall : (H.all fun e ↦
            (listReachable (H.map fun e ↦ (e.1, e.2.1)) [st0] V).contains e.1) = true := by
          cases h : (H.all fun e ↦
              (listReachable (H.map fun e ↦ (e.1, e.2.1)) [st0] V).contains e.1)
          · exact absurd (by change (!(H.all _)) = true; rw [h]; rfl) hreach_not
          · rfl
        intro e he
        have hmem := List.all_eq_true.mp hall e he
        simpa [List.contains_eq_mem] using hmem
      simp only [List.any_eq_true, List.mem_range] at hchk
      rcases hchk with ⟨code, _, hcode⟩
      let W := 1 + maxEdgeWeight H r
      let B := 1 + H.length * W
      let base := linSysBound (V + r) W B H.length + 1
      let mult : ℕ → ℕ := fun j ↦ 1 + (code / base ^ j) % base
      simp only [checkWalkCode, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        beq_iff_eq] at hcode
      rcases hcode with ⟨hkirch, hweight⟩
      -- Build edge multiplicity vector `x : Fin edges.length → ℕ`
      have hidx_eq : ∀ i : Fin edges.length,
          ((mask / 2 ^ i.val) % 2 == 1) = true ↔
            ∃ j : Fin H.length, idxs[j.val]'(hH_len ▸ j.isLt) = i.val := by
        intro i
        constructor
        · intro hm
          have hi_mem : i.val ∈ idxs :=
            List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, hm⟩
          rcases List.getElem_of_mem hi_mem with ⟨j, hj, hjeq⟩
          exact ⟨⟨j, hH_len.symm ▸ hj⟩, hjeq⟩
        · rintro ⟨j, hjeq⟩
          have hj' : j.val < idxs.length := hH_len ▸ j.isLt
          have hi_mem : i.val ∈ idxs := hjeq ▸ List.getElem_mem hj'
          exact (List.mem_filter.mp hi_mem).2
      classical
      let x : Fin edges.length → ℕ := fun i ↦
        if h : ∃ j : Fin H.length, idxs[j.val]'(hH_len ▸ j.isLt) = i.val then
          mult h.choose.val
        else 0
      have hx_pos : ∀ i : Fin edges.length, 0 < x i ↔ (mask / 2 ^ i.val) % 2 == 1 := by
        intro i
        dsimp only [x]
        split_ifs with hex
        · simp only [mult]; exact ⟨fun _ ↦ (hidx_eq i).mpr hex, fun _ ↦ by omega⟩
        · exact ⟨fun h ↦ by omega, fun hm ↦ absurd ((hidx_eq i).mp hm) hex⟩
      have hx_at : ∀ j : Fin H.length,
          x ⟨idxs[j.val]'(hH_len ▸ j.isLt), hidx_lt ⟨j.val, hH_len ▸ j.isLt⟩⟩ = mult j.val := by
        intro j
        have hex : ∃ j' : Fin H.length, idxs[j'.val]'(hH_len ▸ j'.isLt) =
            idxs[j.val]'(hH_len ▸ j.isLt) := ⟨j, rfl⟩
        simp only [x, hex, ↓reduceDIte]
        have hch : hex.choose = j := by
          have hc1 : hex.choose.val < idxs.length := by have := hex.choose.isLt; omega
          have hfin := hidx_inj ⟨hex.choose.val, hc1⟩
            ⟨j.val, hH_len ▸ j.isLt⟩ hex.choose_spec
          exact Fin.ext (congrArg (fun z : Fin idxs.length ↦ z.val) hfin)
        rw [hch]
      have hsum_H_eq : ∀ (f : ZEdge → ℕ → ℕ),
          (∑ i : Fin edges.length, if 0 < x i then f (edges[i.val]'i.isLt) (x i) else 0) =
          ((List.range H.length).map fun j ↦
            match H[j]? with
            | some e => f e (mult j)
            | none => 0).sum := by
        intro f
        rw [sum_map_range_eq_fin_sum]
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin edges.length ↦ 0 < x i)
          (Finset.subset_univ _)]
        · refine Finset.sum_bij (fun i hi ↦ ((hidx_eq i).mp ((hx_pos i).mp
              (Finset.mem_filter.mp hi).2)).choose)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ hi₁ i₂ hi₂ heq ↦ by
              have h1 := ((hidx_eq i₁).mp ((hx_pos i₁).mp (Finset.mem_filter.mp hi₁).2)).choose_spec
              have h2 := ((hidx_eq i₂).mp ((hx_pos i₂).mp (Finset.mem_filter.mp hi₂).2)).choose_spec
              rw [heq] at h1
              exact Fin.ext (h1.symm.trans h2))
            (fun j _ ↦ ?_)
            (fun i hi ↦ ?_)
          · let i₀ : Fin edges.length :=
              ⟨idxs[j.val]'(hH_len ▸ j.isLt), hidx_lt ⟨j.val, hH_len ▸ j.isLt⟩⟩
            have hi₀_pos : 0 < x i₀ := by rw [hx_at j]; simp only [mult]; omega
            refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_pos⟩, ?_⟩
            have hch := ((hidx_eq i₀).mp ((hx_pos i₀).mp hi₀_pos)).choose_spec
            have hc1 : ((hidx_eq i₀).mp ((hx_pos i₀).mp hi₀_pos)).choose.val < idxs.length := by
              have := ((hidx_eq i₀).mp ((hx_pos i₀).mp hi₀_pos)).choose.isLt; omega
            have hfin := hidx_inj ⟨_, hc1⟩ ⟨j.val, hH_len ▸ j.isLt⟩ hch
            exact Fin.ext (congrArg (fun z : Fin idxs.length ↦ z.val) hfin)
          · have hi_pos : 0 < x i := (Finset.mem_filter.mp hi).2
            let j := ((hidx_eq i).mp ((hx_pos i).mp hi_pos)).choose
            have hjeq : idxs[j.val]'(hH_len ▸ j.isLt) = i.val :=
              ((hidx_eq i).mp ((hx_pos i).mp hi_pos)).choose_spec
            have hi_eq : i =
                ⟨idxs[j.val]'(hH_len ▸ j.isLt), hidx_lt ⟨j.val, hH_len ▸ j.isLt⟩⟩ :=
              Fin.ext hjeq.symm
            rcases hH_get j with ⟨hj1, hj2, hHget⟩
            simp only [hi_pos, ↓reduceIte]
            change f (edges[i.val]'i.isLt) (x i) =
              match H[j.val]? with | some e => f e (mult j.val) | none => 0
            rw [List.getElem?_eq_getElem j.isLt, hi_eq, hx_at j, hHget]
        · intro i _ hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [hi, ↓reduceIte]
      have hbal : ∀ v, (edgeOutDeg edges x v : ℤ) - (edgeInDeg edges x v : ℤ) =
          (if v = st0 then 1 else 0) - (if v = qf then 1 else 0) := by
        intro v
        by_cases hv : v < V
        · have hk := hkirch v hv
          have hout_eq : edgeOutDeg edges x v = ((List.range H.length).map fun j ↦
              match H[j]? with | some e => if e.1 == v then mult j else 0 | none => 0).sum := by
            rw [← hsum_H_eq (fun e m ↦ if e.1 == v then m else 0)]
            rw [edgeOutDeg_eq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hpos : 0 < x i
            · simp [hpos]
            · have hx0 : x i = 0 := by omega
              simp [hx0]
          have hin_eq : edgeInDeg edges x v = ((List.range H.length).map fun j ↦
              match H[j]? with | some e => if e.2.1 == v then mult j else 0 | none => 0).sum := by
            rw [← hsum_H_eq (fun e m ↦ if e.2.1 == v then m else 0)]
            rw [edgeInDeg_eq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hpos : 0 < x i
            · simp [hpos]
            · have hx0 : x i = 0 := by omega
              simp [hx0]
          rw [hout_eq, hin_eq]
          simp only [beq_iff_eq]
          have hk' : ((List.range H.length).map fun j ↦
              match H[j]? with | some e => if e.1 = v then mult j else 0 | none => 0).sum +
              (if v = qf then 1 else 0) =
            ((List.range H.length).map fun j ↦
              match H[j]? with | some e => if e.2.1 = v then mult j else 0 | none => 0).sum +
              (if v = st0 then 1 else 0) := hk
          split_ifs at hk' ⊢ <;> omega
        · have hout0 : edgeOutDeg edges x v = 0 := by
            apply Finset.sum_eq_zero; intro i _
            have := (hedges _ (List.getElem_mem i.isLt)).1
            simp only [show ¬(edges[i.val]'i.isLt).1 = v by omega, ↓reduceIte]
          have hin0 : edgeInDeg edges x v = 0 := by
            apply Finset.sum_eq_zero; intro i _
            have := (hedges _ (List.getElem_mem i.isLt)).2
            simp only [show ¬(edges[i.val]'i.isLt).2.1 = v by omega, ↓reduceIte]
          rw [hout0, hin0]
          simp only [show ¬v = st0 by omega, show ¬v = qf by omega, ↓reduceIte, Nat.cast_zero]
      have hreach : ∀ i : Fin edges.length, 0 < x i →
          (edges[i.val]'i.isLt).1 ∈ listReachable (activeEdgePairs edges x) [st0] V := by
        intro i hi
        rw [activeEdgePairs_eq_selectMask edges mask x hx_pos]
        rcases (hidx_eq i).mp ((hx_pos i).mp hi) with ⟨j, hjeq⟩
        rcases hH_get j with ⟨hj1, hj2, hHget⟩
        have he_mem : edges[i.val]'i.isLt ∈ H := by
          have : H[j.val]'j.isLt = edges[i.val]'i.isLt := by
            rw [hHget]; congr 1
          rw [← this]; exact List.getElem_mem j.isLt
        exact hreachOk _ he_mem
      rcases (exists_edgeWalk_counts_iff edges V st0 qf hedges hst0 x).mpr ⟨hbal, hreach⟩ with
        ⟨is, hwalk, hcnt⟩
      refine ⟨qf, hqf_acc, is, hwalk, fun k ↦ ?_⟩
      rw [hsum_count is k.val]
      have hpos_sum : ∑ i : Fin edges.length,
            (x i : ℤ) * (zCoordPos (edges[i.val]'i.isLt).2.2 k.val : ℤ) =
          ∑ i : Fin edges.length,
            (x i : ℤ) * (zCoordNeg (edges[i.val]'i.isLt).2.2 k.val : ℤ) := by
        have hw := hweight k.val k.isLt
        have hP : (∑ i : Fin edges.length, x i * zCoordPos (edges[i.val]'i.isLt).2.2 k.val) =
            ((List.range H.length).map fun j ↦
              match H[j]? with | some e => zCoordPos e.2.2 k.val * mult j | none => 0).sum := by
          rw [← hsum_H_eq (fun e m ↦ zCoordPos e.2.2 k.val * m)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hpos : 0 < x i
          · simp only [hpos, ↓reduceIte, Nat.mul_comm]
          · have hx0 : x i = 0 := by omega
            simp [hx0]
        have hN : (∑ i : Fin edges.length, x i * zCoordNeg (edges[i.val]'i.isLt).2.2 k.val) =
            ((List.range H.length).map fun j ↦
              match H[j]? with | some e => zCoordNeg e.2.2 k.val * mult j | none => 0).sum := by
          rw [← hsum_H_eq (fun e m ↦ zCoordNeg e.2.2 k.val * m)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hpos : 0 < x i
          · simp only [hpos, ↓reduceIte, Nat.mul_comm]
          · have hx0 : x i = 0 := by omega
            simp [hx0]
        have hnat : (∑ i : Fin edges.length, x i * zCoordPos (edges[i.val]'i.isLt).2.2 k.val) =
            (∑ i : Fin edges.length, x i * zCoordNeg (edges[i.val]'i.isLt).2.2 k.val) := by
          rw [hP, hN, hw]
        exact_mod_cast hnat
      simp_rw [hcnt, zCoord_eq_sub, mul_sub, Finset.sum_sub_distrib, hpos_sum, sub_self]
  · rintro ⟨qf, hqf_acc, is, hwalk, hzero⟩
    simp only [hasZeroWeightWalk, List.any_eq_true, List.mem_filter, decide_eq_true_eq,
      Bool.or_eq_true, beq_iff_eq]
    refine ⟨qf, ⟨hqf_acc, hacc qf hqf_acc⟩, ?_⟩
    cases is with
    | nil =>
      cases hwalk
      exact Or.inl rfl
    | cons i₀ rest =>
      right
      let is' := i₀ :: rest
      let x : Fin edges.length → ℕ := fun i ↦ is'.count i
      let bit : Fin edges.length → ℕ := fun i ↦ if 0 < x i then 1 else 0
      let mask : ℕ := ∑ i : Fin edges.length, bit i * 2 ^ i.val
      have hbit_lt : ∀ i, bit i < 2 := fun i ↦ by dsimp only [bit]; split_ifs <;> decide
      have hmask_lt : mask < 2 ^ edges.length := nat_base_encode_lt (by decide) bit hbit_lt
      have hmask_pos : 0 < mask := by
        have hi0 : 0 < x i₀ := by simp [x, is']
        have hterm : 2 ^ i₀.val ≤ mask := by
          have := Finset.single_le_sum (f := fun i : Fin edges.length ↦ bit i * 2 ^ i.val)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
          have hbit0 : bit i₀ = 1 := by simp only [bit, hi0, ↓reduceIte]
          rw [hbit0, one_mul] at this
          exact this
        have hpow : 0 < 2 ^ i₀.val := pow_pos (by decide) _
        omega
      have hmask_bit : ∀ i : Fin edges.length, 0 < x i ↔ (mask / 2 ^ i.val) % 2 == 1 := by
        intro i
        have hd := nat_base_decode (by decide : 0 < 2) bit hbit_lt i
        change (mask / 2 ^ i.val) % 2 = bit i at hd
        rw [hd]; dsimp only [bit]
        by_cases h : 0 < x i
        · simp [h]
        · simp [h]
      refine ⟨mask, ⟨List.mem_range.mpr hmask_lt, hmask_pos⟩, ?_⟩
      let H := selectMaskEdges edges mask
      let idxs := (List.range edges.length).filter fun i ↦ (mask / 2 ^ i) % 2 == 1
      rcases selectMaskEdges_props edges mask with ⟨hH_len, hidx_lt, hidx_inj, hH_get⟩
      have hH_len' : H.length = idxs.length := hH_len
      rcases (exists_edgeWalk_counts_iff edges V st0 qf hedges hst0 x).mp
          ⟨is', hwalk, fun _ ↦ rfl⟩ with ⟨hbal, hreach⟩
      have hact_eq := activeEdgePairs_eq_selectMask edges mask x hmask_bit
      have hreachOk :
          (H.all fun e ↦
            (listReachable (H.map fun e ↦ (e.1, e.2.1)) [st0] V).contains e.1) = true := by
        rw [List.all_eq_true]
        intro e he
        rcases List.getElem_of_mem he with ⟨j, hj, rfl⟩
        rcases hH_get ⟨j, hj⟩ with ⟨hj1, hj2, hHget⟩
        rw [hHget, List.contains_eq_mem, decide_eq_true_eq, ← hact_eq]
        let i : Fin edges.length := ⟨idxs[j]'hj1, hj2⟩
        have hmem : idxs[j]'hj1 ∈ idxs := List.getElem_mem hj1
        have hxi : 0 < x i := (hmask_bit i).mpr (List.mem_filter.mp hmem).2
        exact hreach i hxi
      change checkActiveSubset V r st0 qf H = true
      simp only [checkActiveSubset, hreachOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.any_eq_true, List.mem_range]
      -- Construct the `(V + r) × H.length` linear system for `y_j = x(idx_j) - 1`
      let W := 1 + maxEdgeWeight H r
      let B := 1 + H.length * W
      let base := linSysBound (V + r) W B H.length + 1
      let A : Matrix (Fin (V + r)) (Fin H.length) ℤ := Matrix.of fun row j ↦
        if hrow : row.val < V then
          (if (H[j.val]'j.isLt).1 = row.val then (1 : ℤ) else 0) -
          (if (H[j.val]'j.isLt).2.1 = row.val then (1 : ℤ) else 0)
        else
          zCoord (H[j.val]'j.isLt).2.2 (row.val - V)
      let b : Fin (V + r) → ℤ := fun row ↦
        if hrow : row.val < V then
          ((if row.val = st0 then (1 : ℤ) else 0) - (if row.val = qf then (1 : ℤ) else 0)) -
          ∑ j : Fin H.length,
            ((if (H[j.val]'j.isLt).1 = row.val then (1 : ℤ) else 0) -
             (if (H[j.val]'j.isLt).2.1 = row.val then (1 : ℤ) else 0))
        else
          - ∑ j : Fin H.length, zCoord (H[j.val]'j.isLt).2.2 (row.val - V)
      have hA_bd : ∀ row j, (A row j).natAbs ≤ W := by
        intro row j
        dsimp only [A, Matrix.of_apply, W]
        by_cases hrow : row.val < V
        · simp only [hrow, ↓reduceDIte]
          split_ifs <;> simp
        · simp only [hrow, ↓reduceDIte]
          have hlt : row.val - V < r := by omega
          have h1 := zCoord_natAbs_le (H[j.val]'j.isLt).2.2 (row.val - V)
          have h2 := maxEdgeWeight_ge (List.getElem_mem j.isLt) hlt
          omega
      have hb_bd : ∀ row, (b row).natAbs ≤ B := by
        intro row
        dsimp only [b, B]
        by_cases hrow : row.val < V
        · simp only [hrow, ↓reduceDIte]
          have h1 := Int.natAbs_sub_le
            ((if row.val = st0 then (1 : ℤ) else 0) - (if row.val = qf then (1 : ℤ) else 0))
            (∑ j : Fin H.length, ((if (H[j.val]'j.isLt).1 = row.val then (1 : ℤ) else 0) -
              (if (H[j.val]'j.isLt).2.1 = row.val then (1 : ℤ) else 0)))
          have h1a : ((if row.val = st0 then (1 : ℤ) else 0) -
              (if row.val = qf then (1 : ℤ) else 0)).natAbs ≤ 1 := by
            split_ifs <;> simp
          have h1b : (∑ j : Fin H.length,
              ((if (H[j.val]'j.isLt).1 = row.val then (1 : ℤ) else 0) -
              (if (H[j.val]'j.isLt).2.1 = row.val then (1 : ℤ) else 0))).natAbs ≤
              H.length * W := by
            refine le_trans (Int.natAbs_sum_le _ _) ?_
            calc
              ∑ j : Fin H.length, ((if (H[j.val]'j.isLt).1 = row.val then (1 : ℤ) else 0) -
                  (if (H[j.val]'j.isLt).2.1 = row.val then (1 : ℤ) else 0)).natAbs
                  ≤ ∑ _ : Fin H.length, W := Finset.sum_le_sum fun j _ ↦ by
                    dsimp only [W]; split_ifs <;> simp
              _ = H.length * W := by simp
          omega
        · simp only [hrow, ↓reduceDIte, Int.natAbs_neg]
          refine le_trans (Int.natAbs_sum_le _ _) ?_
          have hlt : row.val - V < r := by omega
          have hsum_le : ∑ j : Fin H.length, (zCoord (H[j.val]'j.isLt).2.2 (row.val - V)).natAbs ≤
              H.length * W := by
            calc
              ∑ j : Fin H.length, (zCoord (H[j.val]'j.isLt).2.2 (row.val - V)).natAbs
                  ≤ ∑ _ : Fin H.length, W := Finset.sum_le_sum fun j _ ↦ by
                    have h1 := zCoord_natAbs_le (H[j.val]'j.isLt).2.2 (row.val - V)
                    have h2 := maxEdgeWeight_ge (List.getElem_mem j.isLt) hlt
                    dsimp only [W]; omega
              _ = H.length * W := by simp
          omega
      -- Show `y0 j = x (idx_j) - 1` solves `A *ᵥ y0 = b`
      let idxOf : Fin H.length → Fin edges.length :=
        fun j ↦ ⟨idxs[j.val]'(hH_len ▸ j.isLt), hidx_lt ⟨j.val, hH_len ▸ j.isLt⟩⟩
      have hidxOf_pos : ∀ j : Fin H.length, 0 < x (idxOf j) := fun j ↦ by
        have hj' : j.val < idxs.length := hH_len ▸ j.isLt
        exact (hmask_bit (idxOf j)).mpr (List.mem_filter.mp (List.getElem_mem hj')).2
      have hH_idxOf : ∀ j : Fin H.length,
          H[j.val]'j.isLt = edges[(idxOf j).val]'(idxOf j).isLt := by
        intro j; rcases hH_get j with ⟨_, _, hHget⟩; exact hHget
      have hmem_idxs : ∀ i : Fin edges.length, 0 < x i → i.val ∈ idxs := fun i hi ↦
        List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, (hmask_bit i).mp hi⟩
      have hsum_edges_H : ∀ (f : ZEdge → ℕ → ℤ), (∀ e, f e 0 = 0) →
          (∑ i : Fin edges.length, f (edges[i.val]'i.isLt) (x i)) =
          ∑ j : Fin H.length, f (H[j.val]'j.isLt) (x (idxOf j)) := by
        intro f hf0
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin edges.length ↦ 0 < x i)
          (Finset.subset_univ _)]
        · refine Finset.sum_bij
            (fun i hi ↦
              ⟨(List.getElem_of_mem (hmem_idxs i (Finset.mem_filter.mp hi).2)).choose,
               hH_len.symm ▸ (List.getElem_of_mem
                 (hmem_idxs i (Finset.mem_filter.mp hi).2)).choose_spec.choose⟩)
            (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
          · intro i₁ hi₁ i₂ hi₂ heq
            have h1 := (List.getElem_of_mem
              (hmem_idxs i₁ (Finset.mem_filter.mp hi₁).2)).choose_spec.choose_spec
            have h2 := (List.getElem_of_mem
              (hmem_idxs i₂ (Finset.mem_filter.mp hi₂).2)).choose_spec.choose_spec
            have hv : (List.getElem_of_mem (hmem_idxs i₁ (Finset.mem_filter.mp hi₁).2)).choose =
                (List.getElem_of_mem (hmem_idxs i₂ (Finset.mem_filter.mp hi₂).2)).choose :=
              congrArg Fin.val heq
            exact Fin.ext (by rw [← h1, ← h2]; congr 1)
          · intro j _
            refine ⟨idxOf j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidxOf_pos j⟩, ?_⟩
            have hsp := (List.getElem_of_mem (hmem_idxs (idxOf j) (hidxOf_pos j))).choose_spec
            have hfin := hidx_inj ⟨_, hsp.choose⟩ ⟨j.val, hH_len ▸ j.isLt⟩ hsp.choose_spec
            exact Fin.ext (congrArg (fun z : Fin idxs.length ↦ z.val) hfin)
          · intro i hi
            have hm := hmem_idxs i (Finset.mem_filter.mp hi).2
            let j : Fin H.length := ⟨(List.getElem_of_mem hm).choose,
              hH_len.symm ▸ (List.getElem_of_mem hm).choose_spec.choose⟩
            have hjeq : idxOf j = i := Fin.ext (List.getElem_of_mem hm).choose_spec.choose_spec
            rw [hH_idxOf j, hjeq]
        · intro i _ hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hx0 : x i = 0 := by omega
          rw [hx0, hf0]
      let y0 : Fin H.length → ℕ := fun j ↦ x (idxOf j) - 1
      have hy0_sol : ∀ row, ∑ j : Fin H.length, A row j * (y0 j : ℤ) = b row := by
        intro row
        have hy1 : ∀ j : Fin H.length, (y0 j : ℤ) + 1 = (x (idxOf j) : ℤ) := fun j ↦ by
          have := hidxOf_pos j; dsimp only [y0]; omega
        dsimp only [A, b, Matrix.of_apply]
        by_cases hrow : row.val < V
        · simp only [hrow, ↓reduceDIte]
          have hb_row := hbal row.val
          have hdiff_edges : (edgeOutDeg edges x row.val : ℤ) - (edgeInDeg edges x row.val : ℤ) =
              ∑ j : Fin H.length,
                ((if (H[j.val]'j.isLt).1 = row.val then (1 : ℤ) else 0) -
                 (if (H[j.val]'j.isLt).2.1 = row.val then (1 : ℤ) else 0)) * (x (idxOf j) : ℤ) := by
            rw [edgeOutDeg_eq, edgeInDeg_eq]
            push_cast
            rw [← Finset.sum_sub_distrib]
            have := hsum_edges_H (fun e m ↦ ((if e.1 = row.val then (1 : ℤ) else 0) -
              (if e.2.1 = row.val then (1 : ℤ) else 0)) * (m : ℤ)) (fun _ ↦ by simp)
            rw [← this]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> ring
          have hadd : (∑ j : Fin H.length,
              ((if (H[j.val]'j.isLt).1 = row.val then (1 : ℤ) else 0) -
               (if (H[j.val]'j.isLt).2.1 = row.val then (1 : ℤ) else 0)) * (y0 j : ℤ)) +
              (∑ j : Fin H.length,
              ((if (H[j.val]'j.isLt).1 = row.val then (1 : ℤ) else 0) -
               (if (H[j.val]'j.isLt).2.1 = row.val then (1 : ℤ) else 0))) =
              (edgeOutDeg edges x row.val : ℤ) - (edgeInDeg edges x row.val : ℤ) := by
            rw [hdiff_edges, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← hy1 j]; ring
          linarith
        · simp only [hrow, ↓reduceDIte]
          have hklt : row.val - V < r := by omega
          have hzk := hzero ⟨row.val - V, hklt⟩
          rw [hsum_count is' (row.val - V)] at hzk
          have hsum_z : (∑ j : Fin H.length, zCoord (H[j.val]'j.isLt).2.2 (row.val - V) *
              (x (idxOf j) : ℤ)) = 0 := by
            have := hsum_edges_H (fun e m ↦ zCoord e.2.2 (row.val - V) * (m : ℤ))
              (fun _ ↦ by simp)
            rw [← this]
            convert hzk using 1
            refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
          have hadd : (∑ j : Fin H.length,
                zCoord (H[j.val]'j.isLt).2.2 (row.val - V) * (y0 j : ℤ)) +
              (∑ j : Fin H.length, zCoord (H[j.val]'j.isLt).2.2 (row.val - V)) = 0 := by
            rw [← hsum_z, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← hy1 j]; ring
          linarith
      rcases exists_bounded_nat_sol (V + r) H.length A b W B hA_bd hb_bd ⟨y0, hy0_sol⟩ with
        ⟨y, hy_sol, hy_bd⟩
      have hbase_pos : 0 < base := Nat.succ_pos _
      have hy_lt : ∀ j, y j < base := fun j ↦ Nat.lt_succ_of_le (hy_bd j)
      let code : ℕ := ∑ j : Fin H.length, y j * base ^ j.val
      refine ⟨code, nat_base_encode_lt hbase_pos y hy_lt, ?_⟩
      have hdec : ∀ j : Fin H.length, (code / base ^ j.val) % base = y j :=
        nat_base_decode hbase_pos y hy_lt
      simp only [checkWalkCode, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
      constructor
      · intro v hv
        have hrow := hy_sol ⟨v, by omega⟩
        simp only [A, b, Matrix.of_apply, hv, ↓reduceDIte] at hrow
        have hsum_eq : ∀ (f : ZEdge → ℕ),
            ((List.range H.length).map fun j ↦
              match H[j]? with
              | some e => if f e = v then 1 + (code / base ^ j) % base else 0
              | none => 0).sum =
            ∑ j : Fin H.length, if f (H[j.val]'j.isLt) = v then 1 + y j else 0 := by
          intro f
          rw [sum_map_range_eq_fin_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [List.getElem?_eq_getElem j.isLt, hdec j]
        rw [hsum_eq Prod.fst, hsum_eq (fun e ↦ e.2.1)]
        have hZ : ((∑ j : Fin H.length, if (H[j.val]'j.isLt).1 = v then 1 + y j else 0 : ℕ) : ℤ) +
            ((if v = qf then 1 else 0 : ℕ) : ℤ) =
            ((∑ j : Fin H.length, if (H[j.val]'j.isLt).2.1 = v then 1 + y j else 0 : ℕ) : ℤ) +
            ((if v = st0 then 1 else 0 : ℕ) : ℤ) := by
          have h1 : ((∑ j : Fin H.length, if (H[j.val]'j.isLt).1 = v then 1 + y j else 0 : ℕ) : ℤ) -
              ((∑ j : Fin H.length, if (H[j.val]'j.isLt).2.1 = v then 1 + y j else 0 : ℕ) : ℤ) =
              (∑ j : Fin H.length,
                ((if (H[j.val]'j.isLt).1 = v then (1 : ℤ) else 0) -
                 (if (H[j.val]'j.isLt).2.1 = v then (1 : ℤ) else 0)) * (y j : ℤ)) +
              (∑ j : Fin H.length,
                ((if (H[j.val]'j.isLt).1 = v then (1 : ℤ) else 0) -
                 (if (H[j.val]'j.isLt).2.1 = v then (1 : ℤ) else 0))) := by
            push_cast
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> ring
          rw [hrow] at h1
          split_ifs at h1 ⊢ <;> omega
        exact_mod_cast hZ
      · intro k hk
        have hrow := hy_sol ⟨V + k, by omega⟩
        simp only [A, b, Matrix.of_apply, show ¬(V + k < V) by omega, ↓reduceDIte,
          Nat.add_sub_cancel_left] at hrow
        have hsum_eq : ∀ (f : List (Bool × ℕ) → ℕ → ℕ),
            ((List.range H.length).map fun j ↦
              match H[j]? with
              | some e => f e.2.2 k * (1 + (code / base ^ j) % base)
              | none => 0).sum =
            ∑ j : Fin H.length, f (H[j.val]'j.isLt).2.2 k * (1 + y j) := by
          intro f
          rw [sum_map_range_eq_fin_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [List.getElem?_eq_getElem j.isLt, hdec j]
        rw [hsum_eq zCoordPos, hsum_eq zCoordNeg]
        have hZ : ((∑ j : Fin H.length, zCoordPos (H[j.val]'j.isLt).2.2 k * (1 + y j) : ℕ) : ℤ) -
            ((∑ j : Fin H.length, zCoordNeg (H[j.val]'j.isLt).2.2 k * (1 + y j) : ℕ) : ℤ) = 0 := by
          push_cast
          rw [← Finset.sum_sub_distrib]
          have h1 : (∑ j : Fin H.length,
              ((zCoordPos (H[j.val]'j.isLt).2.2 k : ℤ) * (1 + (y j : ℤ)) -
               (zCoordNeg (H[j.val]'j.isLt).2.2 k : ℤ) * (1 + (y j : ℤ)))) =
              (∑ j : Fin H.length, zCoord (H[j.val]'j.isLt).2.2 k * (y j : ℤ)) +
              (∑ j : Fin H.length, zCoord (H[j.val]'j.isLt).2.2 k) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [zCoord_eq_sub]; ring
          rw [h1, hrow]; ring
        have hZeq : ((∑ j : Fin H.length, zCoordPos (H[j.val]'j.isLt).2.2 k * (1 + y j) : ℕ) : ℤ) =
            ((∑ j : Fin H.length, zCoordNeg (H[j.val]'j.isLt).2.2 k * (1 + y j) : ℕ) : ℤ) := by
          omega
        exact_mod_cast hZeq

/-! ### Primitive recursiveness of `hasZeroWeightWalk` -/

private lemma primrec_nat_factorial : Primrec Nat.factorial :=
  (Primrec.nat_rec' Primrec.id (.const 1)
    (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg ((n + 1) * ·) ih

private lemma primrec_linSysBound :
    Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ linSysBound p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hm : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hW : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hB : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hn : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hK : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
      2 * Nat.factorial (p.1.1 + 1) * (p.1.2 + 1) ^ (p.1.1 + 2) + 2 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (.const 2) (primrec_nat_factorial.comp (Primrec.succ.comp hm)))
        (Primrec.nat_pow.comp (Primrec.succ.comp hW) (Primrec.nat_add.comp hm (.const 2))))
      (.const 2)
  exact (Primrec.nat_mul.comp (Primrec.succ.comp hB)
    (Primrec.nat_pow.comp hK (Primrec.succ.comp hn))).of_eq fun _ ↦ rfl

private lemma primrec_maxEdgeWeight : Primrec₂ maxEdgeWeight := by
  have hinner : Primrec fun p : (ℕ × ZEdge) × ℕ ↦
      (List.range p.1.1).foldr
        (fun k m ↦ max (zCoordPos p.1.2.2.2 k + zCoordNeg p.1.2.2.2 k) m) p.2 :=
    Primrec.list_foldr (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
      (Primrec.nat_max.comp
        (Primrec.nat_add.comp
          (primrec_zCoordPos.comp
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
            (Primrec.fst.comp Primrec.snd))
          (primrec_zCoordNeg.comp
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
            (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.list_foldr Primrec.fst (.const 0)
    (hinner.comp (Primrec.pair (Primrec.pair (Primrec.snd.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))).to₂).to₂.of_eq fun _ _ ↦ rfl

private lemma primrec_selectMaskEdges : Primrec₂ selectMaskEdges := by
  have hbit : Primrec₂ fun (p : List ZEdge × ℕ) (i : ℕ) ↦ (p.2 / 2 ^ i) % 2 == 1 :=
    (Primrec.beq.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.nat_pow.comp (.const 2) Primrec.snd))
        (.const 2))
      (.const 1)).to₂
  have hfilt : Primrec fun p : List ZEdge × ℕ ↦
      (List.range p.1.length).filter fun i ↦ (p.2 / 2 ^ i) % 2 == 1 :=
    primrec_list_filter_bool
      (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) hbit
  have hfm : Primrec fun p : List ZEdge × List ℕ ↦ p.2.filterMap fun i ↦ p.1[i]? :=
    primrec_list_filterMap Primrec.snd
      (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact (hfm.comp (Primrec.pair Primrec.fst hfilt)).to₂

private lemma primrec_mult_code :
    Primrec fun p : (ℕ × ℕ) × ℕ ↦ 1 + (p.1.2 / p.1.1 ^ p.2) % p.1.1 :=
  Primrec.nat_add.comp (.const 1)
    (Primrec.nat_mod.comp
      (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_pow.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (Primrec.fst.comp Primrec.fst))

private lemma primrec_checkWalkCode_kirch :
    Primrec fun p : ((ℕ × ℕ) × (ℕ × List ZEdge)) × (ℕ × ℕ) ↦
      let V := p.1.1.1; let st0 := p.1.1.2; let qf := p.1.2.1; let H := p.1.2.2
      let base := p.2.1; let code := p.2.2
      let mult : ℕ → ℕ := fun j ↦ 1 + (code / base ^ j) % base
      (List.range V).all fun v ↦
        let outSum := ((List.range H.length).map fun j ↦
          match H[j]? with | some e => if e.1 == v then mult j else 0 | none => 0).sum
        let inSum := ((List.range H.length).map fun j ↦
          match H[j]? with | some e => if e.2.1 == v then mult j else 0 | none => 0).sum
        (outSum + if v == qf then 1 else 0) == (inSum + if v == st0 then 1 else 0) := by
  have hmc : Primrec fun r : (((List ZEdge × (ℕ × ℕ)) × ℕ) × ℕ) × ZEdge ↦
      1 + (r.1.1.1.2.2 / r.1.1.1.2.1 ^ r.1.2) % r.1.1.1.2.1 :=
    primrec_mult_code.comp
      (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.fst))
  have hout : Primrec fun q : (List ZEdge × (ℕ × ℕ)) × ℕ ↦
      ((List.range q.1.1.length).map fun j ↦
        match q.1.1[j]? with
        | some e => if e.1 == q.2 then 1 + (q.1.2.2 / q.1.2.1 ^ j) % q.1.2.1 else 0
        | none => 0).sum := by
    have hstep := (Primrec.option_casesOn (α := ((List ZEdge × (ℕ × ℕ)) × ℕ) × ℕ)
      (Primrec.list_getElem?.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd) (.const 0)
      (Primrec.cond
        (Primrec.beq.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        hmc (.const 0)).to₂).to₂
    exact (primrec_list_nat_sum.comp
      (Primrec.list_map (Primrec.list_range.comp
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))) hstep)).of_eq fun q ↦ by
      congr 1; apply List.map_congr_left; intro j _
      cases q.1.1[j]? with
      | none => rfl
      | some e => cases h : (e.1 == q.2) <;> simp [h]
  have hin : Primrec fun q : (List ZEdge × (ℕ × ℕ)) × ℕ ↦
      ((List.range q.1.1.length).map fun j ↦
        match q.1.1[j]? with
        | some e => if e.2.1 == q.2 then 1 + (q.1.2.2 / q.1.2.1 ^ j) % q.1.2.1 else 0
        | none => 0).sum := by
    have hstep := (Primrec.option_casesOn (α := ((List ZEdge × (ℕ × ℕ)) × ℕ) × ℕ)
      (Primrec.list_getElem?.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd) (.const 0)
      (Primrec.cond
        (Primrec.beq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        hmc (.const 0)).to₂).to₂
    exact (primrec_list_nat_sum.comp
      (Primrec.list_map (Primrec.list_range.comp
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))) hstep)).of_eq fun q ↦ by
      congr 1; apply List.map_congr_left; intro j _
      cases q.1.1[j]? with
      | none => rfl
      | some e => cases h : (e.2.1 == q.2) <;> simp [h]
  have harg : Primrec fun q : (((ℕ × ℕ) × (ℕ × List ZEdge)) × (ℕ × ℕ)) × ℕ ↦
      ((q.1.1.2.2, q.1.2), q.2) :=
    Primrec.pair
      (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.fst))
      Primrec.snd
  have hcheck : Primrec₂ fun (p : ((ℕ × ℕ) × (ℕ × List ZEdge)) × (ℕ × ℕ)) (v : ℕ) ↦
      ((List.range p.1.2.2.length).map fun j ↦
        match p.1.2.2[j]? with
        | some e => if e.1 == v then 1 + (p.2.2 / p.2.1 ^ j) % p.2.1 else 0
        | none => 0).sum + (cond (v == p.1.2.1) 1 0) ==
      ((List.range p.1.2.2.length).map fun j ↦
        match p.1.2.2[j]? with
        | some e => if e.2.1 == v then 1 + (p.2.2 / p.2.1 ^ j) % p.2.1 else 0
        | none => 0).sum + (cond (v == p.1.1.2) 1 0) :=
    (Primrec.beq.comp
      (Primrec.nat_add.comp (hout.comp harg)
        (Primrec.cond
          (Primrec.beq.comp Primrec.snd
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
          (.const 1) (.const 0)))
      (Primrec.nat_add.comp (hin.comp harg)
        (Primrec.cond
          (Primrec.beq.comp Primrec.snd
            (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
          (.const 1) (.const 0)))).to₂
  exact (primrec_list_all_bool
    (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) hcheck).of_eq
    fun p ↦ by
      congr 1; funext v
      cases v == p.1.2.1 <;> cases v == p.1.1.2 <;> rfl

private lemma primrec_checkWalkCode_weight :
    Primrec fun p : (ℕ × List ZEdge) × (ℕ × ℕ) ↦
      let r := p.1.1; let H := p.1.2; let base := p.2.1; let code := p.2.2
      let mult : ℕ → ℕ := fun j ↦ 1 + (code / base ^ j) % base
      (List.range r).all fun k ↦
        let posSum := ((List.range H.length).map fun j ↦
          match H[j]? with | some e => zCoordPos e.2.2 k * mult j | none => 0).sum
        let negSum := ((List.range H.length).map fun j ↦
          match H[j]? with | some e => zCoordNeg e.2.2 k * mult j | none => 0).sum
        posSum == negSum := by
  have hmc : Primrec fun r : (((List ZEdge × (ℕ × ℕ)) × ℕ) × ℕ) × ZEdge ↦
      1 + (r.1.1.1.2.2 / r.1.1.1.2.1 ^ r.1.2) % r.1.1.1.2.1 :=
    primrec_mult_code.comp
      (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.fst))
  have hpos : Primrec fun q : (List ZEdge × (ℕ × ℕ)) × ℕ ↦
      ((List.range q.1.1.length).map fun j ↦
        match q.1.1[j]? with
        | some e => zCoordPos e.2.2 q.2 * (1 + (q.1.2.2 / q.1.2.1 ^ j) % q.1.2.1)
        | none => 0).sum := by
    have hstep := (Primrec.option_casesOn (α := ((List ZEdge × (ℕ × ℕ)) × ℕ) × ℕ)
      (Primrec.list_getElem?.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd) (.const 0)
      (Primrec.nat_mul.comp
        (primrec_zCoordPos.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        hmc).to₂).to₂
    exact (primrec_list_nat_sum.comp
      (Primrec.list_map (Primrec.list_range.comp
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))) hstep)).of_eq fun q ↦ by
      congr 1; apply List.map_congr_left; intro j _
      cases q.1.1[j]? <;> rfl
  have hneg : Primrec fun q : (List ZEdge × (ℕ × ℕ)) × ℕ ↦
      ((List.range q.1.1.length).map fun j ↦
        match q.1.1[j]? with
        | some e => zCoordNeg e.2.2 q.2 * (1 + (q.1.2.2 / q.1.2.1 ^ j) % q.1.2.1)
        | none => 0).sum := by
    have hstep := (Primrec.option_casesOn (α := ((List ZEdge × (ℕ × ℕ)) × ℕ) × ℕ)
      (Primrec.list_getElem?.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd) (.const 0)
      (Primrec.nat_mul.comp
        (primrec_zCoordNeg.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        hmc).to₂).to₂
    exact (primrec_list_nat_sum.comp
      (Primrec.list_map (Primrec.list_range.comp
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))) hstep)).of_eq fun q ↦ by
      congr 1; apply List.map_congr_left; intro j _
      cases q.1.1[j]? <;> rfl
  have harg : Primrec fun q : ((ℕ × List ZEdge) × (ℕ × ℕ)) × ℕ ↦
      ((q.1.1.2, q.1.2), q.2) :=
    Primrec.pair
      (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst))
      Primrec.snd
  exact primrec_list_all_bool (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.beq.comp (hpos.comp harg) (hneg.comp harg)).to₂

private lemma primrec_checkActiveSubset :
    Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List ZEdge ↦
      checkActiveSubset p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2 := by
  have hV : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List ZEdge ↦ p.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hr : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List ZEdge ↦ p.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hst : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List ZEdge ↦ p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hqf : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List ZEdge ↦ p.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hH : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List ZEdge ↦ p.2 := Primrec.snd
  have hpairs : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List ZEdge ↦
      p.2.map fun e ↦ (e.1, e.2.1) :=
    Primrec.list_map hH
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).to₂
  have hreach : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List ZEdge ↦
      listReachable (p.2.map fun e ↦ (e.1, e.2.1)) [p.1.2.1] p.1.1.1 :=
    primrec_listReachable.comp
      (Primrec.pair (Primrec.pair hpairs (Primrec.list_cons.comp hst (.const []))) hV)
  have hcontains : Primrec₂ fun (l : List ℕ) (x : ℕ) ↦ l.contains x :=
    (primrec_list_any_bool Primrec.fst
      (Primrec.beq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂.of_eq fun l x ↦ by
      induction l with
      | nil => rfl
      | cons a as ih => simp only [List.contains_cons, List.any_cons, ih]
  have hreachOk : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List ZEdge ↦
      p.2.all fun e ↦
        (listReachable (p.2.map fun e ↦ (e.1, e.2.1)) [p.1.2.1] p.1.1.1).contains e.1 :=
    primrec_list_all_bool hH
      (hcontains.comp (hreach.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).to₂
  have hW : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List ZEdge ↦ 1 + maxEdgeWeight p.2 p.1.1.2 :=
    Primrec.nat_add.comp (.const 1) (primrec_maxEdgeWeight.comp hH hr)
  have hB : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List ZEdge ↦
      1 + p.2.length * (1 + maxEdgeWeight p.2 p.1.1.2) :=
    Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (Primrec.list_length.comp hH) hW)
  have hbase : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List ZEdge ↦
      linSysBound (p.1.1.1 + p.1.1.2) (1 + maxEdgeWeight p.2 p.1.1.2)
        (1 + p.2.length * (1 + maxEdgeWeight p.2 p.1.1.2)) p.2.length + 1 :=
    Primrec.succ.comp (primrec_linSysBound.comp
      (Primrec.pair (Primrec.pair (Primrec.nat_add.comp hV hr) hW)
        (Primrec.pair hB (Primrec.list_length.comp hH))))
  have hcodeCheck : Primrec₂ fun (p : ((ℕ × ℕ) × (ℕ × ℕ)) × List ZEdge) (code : ℕ) ↦
      checkWalkCode p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2
        (linSysBound (p.1.1.1 + p.1.1.2) (1 + maxEdgeWeight p.2 p.1.1.2)
          (1 + p.2.length * (1 + maxEdgeWeight p.2 p.1.1.2)) p.2.length + 1) code :=
    (Primrec.and.comp
      (primrec_checkWalkCode_kirch.comp
        (Primrec.pair
          (Primrec.pair (Primrec.pair (hV.comp Primrec.fst) (hst.comp Primrec.fst))
            (Primrec.pair (hqf.comp Primrec.fst) (hH.comp Primrec.fst)))
          (Primrec.pair (hbase.comp Primrec.fst) Primrec.snd)))
      (primrec_checkWalkCode_weight.comp
        (Primrec.pair (Primrec.pair (hr.comp Primrec.fst) (hH.comp Primrec.fst))
          (Primrec.pair (hbase.comp Primrec.fst) Primrec.snd)))).to₂
  have hany : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × List ZEdge ↦
      (List.range ((linSysBound (p.1.1.1 + p.1.1.2) (1 + maxEdgeWeight p.2 p.1.1.2)
        (1 + p.2.length * (1 + maxEdgeWeight p.2 p.1.1.2)) p.2.length + 1) ^ p.2.length)).any
        fun code ↦ checkWalkCode p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2
          (linSysBound (p.1.1.1 + p.1.1.2) (1 + maxEdgeWeight p.2 p.1.1.2)
            (1 + p.2.length * (1 + maxEdgeWeight p.2 p.1.1.2)) p.2.length + 1) code :=
    primrec_list_any_bool
      (Primrec.list_range.comp (Primrec.nat_pow.comp hbase (Primrec.list_length.comp hH)))
      hcodeCheck
  exact (Primrec.cond (Primrec.not.comp hreachOk) (.const false) hany).of_eq fun p ↦ by
    unfold checkActiveSubset; dsimp only
    cases h : (p.2.all fun e ↦
        (listReachable (p.2.map fun e ↦ (e.1, e.2.1)) [p.1.2.1] p.1.1.1).contains e.1)
    · simp
    · simp

private lemma primrec_hasZeroWeightWalk_qf :
    Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × List ZEdge ↦
      (q.1.2.1 == q.1.2.2) ||
      ((List.range (2 ^ q.2.length)).filter (0 < ·)).any fun mask ↦
        checkActiveSubset q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 (selectMaskEdges q.2 mask) := by
  have hmasks : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × List ZEdge ↦
      (List.range (2 ^ q.2.length)).filter (0 < ·) :=
    (primrec_list_filter_bool
      (Primrec.list_range.comp
        (Primrec.nat_pow.comp (.const 2) (Primrec.list_length.comp Primrec.snd)))
      (Primrec.nat_lt.comp (.const 0) Primrec.snd).decide.to₂).of_eq fun _ ↦ by congr 1
  have hmaskTest : Primrec₂ fun (q : ((ℕ × ℕ) × (ℕ × ℕ)) × List ZEdge) (mask : ℕ) ↦
      checkActiveSubset q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 (selectMaskEdges q.2 mask) :=
    (primrec_checkActiveSubset.comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (primrec_selectMaskEdges.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂
  exact Primrec.or.comp
    (Primrec.beq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    (primrec_list_any_bool hmasks hmaskTest)

/-- `hasZeroWeightWalk` is primitive recursive. -/
theorem primrec_hasZeroWeightWalk :
    Primrec fun p : ((ℕ × ℕ) × ℕ) × (List ℕ × List ZEdge) ↦
      hasZeroWeightWalk p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2 := by
  have haccF : Primrec fun p : ((ℕ × ℕ) × ℕ) × (List ℕ × List ZEdge) ↦
      p.2.1.filter (· < p.1.1.1) :=
    (primrec_list_filter_bool (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_lt.comp Primrec.snd
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).decide.to₂).of_eq
      fun _ ↦ by congr 1
  have hqfTest : Primrec₂ fun (p : ((ℕ × ℕ) × ℕ) × (List ℕ × List ZEdge)) (qf : ℕ) ↦
      (p.1.2 == qf) || ((List.range (2 ^ p.2.2.length)).filter (0 < ·)).any fun mask ↦
        checkActiveSubset p.1.1.1 p.1.1.2 p.1.2 qf (selectMaskEdges p.2.2 mask) :=
    (primrec_hasZeroWeightWalk_qf.comp
      (Primrec.pair
        (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂
  exact primrec_list_any_bool haccF hqfTest

end Papers.arxiv_2309_02749
