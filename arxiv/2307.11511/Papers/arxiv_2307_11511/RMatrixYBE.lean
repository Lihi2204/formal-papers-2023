module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger Frahm, Sascha Gehrmann, Rafael I.
   Nepomechie, Ana L. Retore, "The $D^{(2)}_{3}$ spin chain and its finite-size spectrum",
   arXiv:2307.11511 (v2), https://arxiv.org/abs/2307.11511v2, DOI:
   https://doi.org/10.1007/JHEP11(2023)095. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11511.RMatrixDefs

/-!
# Yang–Baxter Equation for the $D^{(2)}_3$ R-Matrix

This module proves the Yang–Baxter equation for Jimbo polynomial core `rMatJ` and the normalized
trigonometric $D^{(2)}_3$ R-matrix `rMat`, along with Kronecker-product and scalar-multiplication
compatibility lemmas for `op12`, `op13`, and `op23`.

## Main declarations

* `Papers.arxiv_2307_11511.op12_smul`, `op13_smul`, `op23_smul`: scalar compatibility of the
  three-site embeddings.
* `Papers.arxiv_2307_11511.op23_eq_one_kronecker`,
  `Papers.arxiv_2307_11511.op12_eq_kronecker_one`: Kronecker-product expressions for `op23` and
  `op12`.
* `Papers.arxiv_2307_11511.rMatJ_ybe`: Yang–Baxter equation for `rMatJ`.
* `Papers.arxiv_2307_11511.rMat_ybe`: Yang–Baxter equation for `rMat`.

## Source correspondence

* `Paper.tex` (`arXiv:2307.11511v2`, Section 2.1, Eq.
  `\eqref{YBE}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_11511

open Complex Matrix
open scoped Kronecker

/-! ### Three-site embedding compatibility lemmas -/

theorem op12_smul {n α R : Type*} [Zero R] [SMulZeroClass α R] [DecidableEq n]
    (c : α) (M : Matrix (n × n) (n × n) R) :
    op12 (c • M) = c • op12 M := by
  ext ⟨a, b, k⟩ ⟨d, e, f⟩; simp [Matrix.smul_apply]

theorem op13_smul {n α R : Type*} [Zero R] [SMulZeroClass α R] [DecidableEq n]
    (c : α) (M : Matrix (n × n) (n × n) R) :
    op13 (c • M) = c • op13 M := by
  ext ⟨a, b, k⟩ ⟨d, e, f⟩; simp [Matrix.smul_apply]

theorem op23_smul {n α R : Type*} [Zero R] [SMulZeroClass α R] [DecidableEq n]
    (c : α) (M : Matrix (n × n) (n × n) R) :
    op23 (c • M) = c • op23 M := by
  ext ⟨a, b, k⟩ ⟨d, e, f⟩; simp [Matrix.smul_apply]

theorem op23_eq_one_kronecker {n R : Type*} [MulZeroOneClass R] [DecidableEq n]
    (M : Matrix (n × n) (n × n) R) :
    op23 M = (1 : Matrix n n R) ⊗ₖ M := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩; simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem op12_eq_kronecker_one {n R : Type*} [MulZeroOneClass R] [DecidableEq n]
    (M : Matrix (n × n) (n × n) R) :
    op12 M =
      Matrix.reindex (Equiv.prodAssoc n n n) (Equiv.prodAssoc n n n)
        (M ⊗ₖ (1 : Matrix n n R)) := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩; simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

/-! ### Generic sorted associative-list merge engine -/

private def mergeGo {α : Type} (comb : α → α → Option α)
    (k1 : Nat) (v1 : α) (t1 : List (Nat × α))
    (mergeTail : List (Nat × α) → List (Nat × α)) : List (Nat × α) → List (Nat × α)
  | [] => (k1, v1) :: t1
  | (k2, v2) :: t2 =>
    if k1 < k2 then (k1, v1) :: mergeTail ((k2, v2) :: t2)
    else if k2 < k1 then (k2, v2) :: mergeGo comb k1 v1 t1 mergeTail t2
    else match comb v1 v2 with
      | none => mergeTail t2
      | some v => (k1, v) :: mergeTail t2

private def mergeSorted {α : Type} (comb : α → α → Option α) :
    List (Nat × α) → List (Nat × α) → List (Nat × α)
  | [], l2 => l2
  | (k1, v1) :: t1, l2 => mergeGo comb k1 v1 t1 (mergeSorted comb t1) l2

private def evalList {α : Type} {R : Type*} [CommRing R] (val : Nat → α → R)
    (l : List (Nat × α)) : R :=
  (l.map fun kv ↦ val kv.1 kv.2).sum

private lemma evalList_cons {α : Type} {R : Type*} [CommRing R] (val : Nat → α → R)
    (k : Nat) (v : α) (t : List (Nat × α)) :
    evalList val ((k, v) :: t) = val k v + evalList val t := rfl

private lemma evalList_mergeGo {α : Type} {R : Type*} [CommRing R] (val : Nat → α → R)
    (comb : α → α → Option α)
    (hcomb : ∀ k v1 v2, (comb v1 v2 = none → val k v1 + val k v2 = 0) ∧
      (∀ v, comb v1 v2 = some v → val k v = val k v1 + val k v2))
    (k1 : Nat) (v1 : α) (t1 : List (Nat × α)) (mTail : List (Nat × α) → List (Nat × α))
    (htail : ∀ r, evalList val (mTail r) = evalList val t1 + evalList val r)
    (l2 : List (Nat × α)) :
    evalList val (mergeGo comb k1 v1 t1 mTail l2) =
      evalList val ((k1, v1) :: t1) + evalList val l2 := by
  induction l2 with
  | nil => simp [mergeGo, evalList]
  | cons hd tl ih =>
    obtain ⟨k2, v2⟩ := hd; rw [mergeGo]; split_ifs with h1 h2
    · rw [evalList_cons, htail, evalList_cons, evalList_cons]; ring
    · rw [evalList_cons, ih, evalList_cons, evalList_cons]; ring
    · have hk : k1 = k2 := by omega
      cases hc : comb v1 v2 with
      | none =>
        rw [htail, evalList_cons, evalList_cons, ← hk,
          ← zero_add (evalList val t1 + evalList val tl), ← (hcomb k1 v1 v2).1 hc]; ring
      | some v =>
        rw [evalList_cons, htail, evalList_cons, evalList_cons, ← hk, (hcomb k1 v1 v2).2 v hc]
        ring

private lemma evalList_mergeSorted {α : Type} {R : Type*} [CommRing R] (val : Nat → α → R)
    (comb : α → α → Option α)
    (hcomb : ∀ k v1 v2, (comb v1 v2 = none → val k v1 + val k v2 = 0) ∧
      (∀ v, comb v1 v2 = some v → val k v = val k v1 + val k v2)) (l1 l2 : List (Nat × α)) :
    evalList val (mergeSorted comb l1 l2) = evalList val l1 + evalList val l2 := by
  induction l1 generalizing l2 with
  | nil => simp [mergeSorted, evalList]
  | cons hd tl ih =>
    exact evalList_mergeGo val comb hcomb hd.1 hd.2 tl (mergeSorted comb tl) ih l2

private lemma prop_mergeGo {α : Type} (P : Nat → α → Prop) (comb : α → α → Option α)
    (hcomb : ∀ k v1 v2, P k v1 → P k v2 → ∀ v, comb v1 v2 = some v → P k v)
    {k1 : Nat} {v1 : α} {t1 : List (Nat × α)} (h1 : P k1 v1) (ht1 : ∀ kv ∈ t1, P kv.1 kv.2)
    {mTail : List (Nat × α) → List (Nat × α)}
    (htail : ∀ r, (∀ kv ∈ r, P kv.1 kv.2) → ∀ kv ∈ mTail r, P kv.1 kv.2)
    {l2 : List (Nat × α)} (hl2 : ∀ kv ∈ l2, P kv.1 kv.2) :
    ∀ kv ∈ mergeGo comb k1 v1 t1 mTail l2, P kv.1 kv.2 := by
  induction l2 with
  | nil =>
    rintro kv hkv; rcases List.mem_cons.mp hkv with rfl | hkv <;> [exact h1; exact ht1 _ hkv]
  | cons hd tl ih =>
    obtain ⟨k2, v2⟩ := hd; have h2 := hl2 (k2, v2) (by simp)
    have htl : ∀ kv ∈ tl, P kv.1 kv.2 := fun kv h ↦ hl2 kv (by simp [h])
    rw [mergeGo]; split_ifs
    · rintro kv h; rcases List.mem_cons.mp h with rfl | h <;> [exact h1; exact htail _ hl2 _ h]
    · rintro kv h; rcases List.mem_cons.mp h with rfl | h <;> [exact h2; exact ih htl _ h]
    · have hk : k1 = k2 := by omega
      cases hc : comb v1 v2 with
      | none => exact htail tl htl
      | some v =>
        rintro kv h; rcases List.mem_cons.mp h with rfl | h <;>
          [exact hcomb k1 v1 v2 h1 (hk ▸ h2) v hc; exact htail tl htl _ h]

private lemma prop_mergeSorted {α : Type} (P : Nat → α → Prop) (comb : α → α → Option α)
    (hcomb : ∀ k v1 v2, P k v1 → P k v2 → ∀ v, comb v1 v2 = some v → P k v)
    {l1 l2 : List (Nat × α)} (h1 : ∀ kv ∈ l1, P kv.1 kv.2) (h2 : ∀ kv ∈ l2, P kv.1 kv.2) :
    ∀ kv ∈ mergeSorted comb l1 l2, P kv.1 kv.2 := by
  induction l1 generalizing l2 with
  | nil => simpa [mergeSorted] using h2
  | cons hd tl ih =>
    exact prop_mergeGo P comb hcomb (h1 hd (by simp))
      (fun kv h ↦ h1 kv (by simp [h])) (fun r hr ↦ ih (fun kv h ↦ h1 kv (by simp [h])) hr) h2

private lemma foldl_mergeSorted {α β : Type} {R : Type*} [CommRing R] (val : Nat → α → R)
    (P : Nat → α → Prop) (Q : Nat → β → Prop) (comb : α → α → Option α)
    (hcomb_eval : ∀ k v1 v2, (comb v1 v2 = none → val k v1 + val k v2 = 0) ∧
      (∀ v, comb v1 v2 = some v → val k v = val k v1 + val k v2))
    (hcomb_prop : ∀ k v1 v2, P k v1 → P k v2 → ∀ v, comb v1 v2 = some v → P k v)
    (step : Nat → β → List (Nat × α)) (evalStep : Nat → β → R)
    (hstep_prop : ∀ k v, Q k v → ∀ kv ∈ step k v, P kv.1 kv.2)
    (hstep_eval : ∀ k v, Q k v → evalList val (step k v) = evalStep k v)
    (l : List (Nat × β)) (hl : ∀ kv ∈ l, Q kv.1 kv.2)
    (acc : List (Nat × α)) (hacc : ∀ kv ∈ acc, P kv.1 kv.2) :
    (∀ kv ∈ l.foldl (fun a kv ↦ mergeSorted comb a (step kv.1 kv.2)) acc, P kv.1 kv.2) ∧
    evalList val (l.foldl (fun a kv ↦ mergeSorted comb a (step kv.1 kv.2)) acc) =
      evalList val acc + (l.map fun kv ↦ evalStep kv.1 kv.2).sum := by
  induction l generalizing acc with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]; exact ⟨hacc, trivial⟩
  | cons hd _ ih =>
    obtain ⟨k, v⟩ := hd; have hkv := hl (k, v) (by simp)
    have hih := ih (fun kv h ↦ hl kv (by simp [h])) _
      (prop_mergeSorted P comb hcomb_prop hacc (hstep_prop k v hkv))
    refine ⟨hih.1, ?_⟩; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [hih.2, evalList_mergeSorted val comb hcomb_eval, hstep_eval k v hkv]; ring

/-! ### Bucketed 3-variable polynomials `(dq, (xy, coeff))` -/

private abbrev PolyXY := List (Nat × Int)
private abbrev Poly3 := List (Nat × PolyXY)

private def evalPolyXY {R : Type*} [CommRing R] (x y : R) (p : PolyXY) : R :=
  evalList (fun (xy : Nat) (c : Int) ↦ (c : R) * x ^ (xy / 9) * y ^ (xy % 9)) p

private lemma evalPolyXY_cons {R : Type*} [CommRing R] (x y : R) (xy : Nat) (c : Int)
    (t : PolyXY) :
    evalPolyXY x y ((xy, c) :: t) =
      (c : R) * x ^ (xy / 9) * y ^ (xy % 9) + evalPolyXY x y t := rfl

private def evalPoly3 {R : Type*} [CommRing R] (q x y : R) (p : Poly3) : R :=
  evalList (fun (dq : Nat) (pxy : PolyXY) ↦ q ^ dq * evalPolyXY x y pxy) p

private lemma evalPoly3_cons {R : Type*} [CommRing R] (q x y : R) (dq : Nat) (pxy : PolyXY)
    (t : Poly3) :
    evalPoly3 q x y ((dq, pxy) :: t) = q ^ dq * evalPolyXY x y pxy + evalPoly3 q x y t := rfl

private def combInt (c1 c2 : Int) : Option Int :=
  let c := c1 + c2; if c == 0 then none else some c
private def addPolyXY (p1 p2 : PolyXY) : PolyXY := mergeSorted combInt p1 p2
private def combXY (p1 p2 : PolyXY) : Option PolyXY :=
  let p := addPolyXY p1 p2; if p.isEmpty then none else some p
private def addPoly3 (p1 p2 : Poly3) : Poly3 := mergeSorted combXY p1 p2

private lemma evalPolyXY_add (x y : ℂ) (p1 p2 : PolyXY) :
    evalPolyXY x y (addPolyXY p1 p2) = evalPolyXY x y p1 + evalPolyXY x y p2 :=
  evalList_mergeSorted _ combInt (fun k v1 v2 ↦ by
    rw [combInt]; split_ifs with h
    · have hc : (v1 : ℂ) + (v2 : ℂ) = 0 := by exact_mod_cast beq_iff_eq.mp h
      refine ⟨fun _ ↦ ?_, fun _ hs ↦ (by cases hs)⟩
      rw [← add_mul, ← add_mul, hc, zero_mul, zero_mul]
    · refine ⟨fun hn ↦ (by cases hn), fun v hs ↦ ?_⟩; cases hs; rw [Int.cast_add]; ring) p1 p2

private lemma evalPoly3_add (q x y : ℂ) (p1 p2 : Poly3) :
    evalPoly3 q x y (addPoly3 p1 p2) = evalPoly3 q x y p1 + evalPoly3 q x y p2 :=
  evalList_mergeSorted _ combXY (fun k p1 p2 ↦ by
    rw [combXY]; split_ifs with h
    · have h0 : evalPolyXY x y p1 + evalPolyXY x y p2 = 0 := by
        rw [← evalPolyXY_add, List.isEmpty_iff.mp h]; rfl
      refine ⟨fun _ ↦ ?_, fun _ hs ↦ (by cases hs)⟩; rw [← mul_add, h0, mul_zero]
    · refine ⟨fun hn ↦ (by cases hn), fun p hs ↦ ?_⟩; cases hs; rw [evalPolyXY_add]; ring) p1 p2

private def BoundedXY (dxMax dyMax : Nat) (p : PolyXY) : Prop :=
  ∀ xyc ∈ p, xyc.1 / 9 ≤ dxMax ∧ xyc.1 % 9 ≤ dyMax
private def Bounded (dxMax dyMax : Nat) (p : Poly3) : Prop := ∀ qp ∈ p, BoundedXY dxMax dyMax qp.2
private def boundedB (dxMax dyMax : Nat) (p : Poly3) : Bool :=
  p.all fun qp ↦ qp.2.all fun xyc ↦ decide (xyc.1 / 9 ≤ dxMax) && decide (xyc.1 % 9 ≤ dyMax)
private lemma boundedB_iff {dx dy : Nat} {p : Poly3} :
    boundedB dx dy p = true ↔ Bounded dx dy p := by
  simp [boundedB, Bounded, BoundedXY, List.all_eq_true]
private def BoundedQ (dqMax : Nat) (p : Poly3) : Prop := ∀ qp ∈ p, qp.1 ≤ dqMax
private def boundedQB (dqMax : Nat) (p : Poly3) : Bool := p.all fun qp ↦ decide (qp.1 ≤ dqMax)
private lemma boundedQB_iff {dq : Nat} {p : Poly3} :
    boundedQB dq p = true ↔ BoundedQ dq p := by simp [boundedQB, BoundedQ, List.all_eq_true]
private def polyXYL1 (pxy : PolyXY) : Nat := (pxy.map fun xyc ↦ xyc.2.natAbs).sum
private def poly3L1 (p : Poly3) : Nat := (p.map fun qp ↦ polyXYL1 qp.2).sum
private def shiftXY (p : Poly3) : Poly3 :=
  p.map fun qp ↦ (qp.1, qp.2.map fun xyc ↦ (xyc.1 + (4 - xyc.1 / 9), xyc.2))
private def toPoly3Y (p : Poly3) : Poly3 :=
  p.map fun qp ↦ (qp.1, qp.2.map fun xyc ↦ (xyc.1 / 9, xyc.2))

private lemma shiftXY_div {xy : Nat} (hx : xy / 9 ≤ 4) (_hy : xy % 9 = 0) :
    (xy + (4 - xy / 9)) / 9 = xy / 9 ∧ (xy + (4 - xy / 9)) % 9 = 4 - xy / 9 := by
  have hxy : xy = 9 * (xy / 9) := by omega
  have hlt : 4 - xy / 9 < 9 := by omega
  constructor
  · nth_rw 1 [hxy]; rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, add_zero]
  · nth_rw 1 [hxy]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma boundedQ_map_xy {dqMax : Nat} (f : PolyXY → PolyXY) {p : Poly3}
    (hq : BoundedQ dqMax p) : BoundedQ dqMax (p.map fun qp ↦ (qp.1, f qp.2)) := by
  rintro qp h; rcases List.mem_map.mp h with ⟨⟨dq, pxy⟩, hqp, rfl⟩; exact hq (dq, pxy) hqp

private lemma bounded_shiftXY {p : Poly3} (hp : Bounded 4 0 p) : Bounded 4 4 (shiftXY p) := by
  rintro qp h1 xyc h2; rcases List.mem_map.mp h1 with ⟨⟨dq, pxy⟩, hqp, rfl⟩
  rcases List.mem_map.mp h2 with ⟨⟨xy, c⟩, hxy, rfl⟩
  obtain ⟨hx, _⟩ := hp (dq, pxy) hqp (xy, c) hxy
  have hdiv := shiftXY_div hx (by omega); rw [hdiv.1, hdiv.2]; omega

private lemma bounded_toPoly3Y {p : Poly3} (hp : Bounded 4 0 p) : Bounded 0 4 (toPoly3Y p) := by
  rintro qp h1 xyc h2; rcases List.mem_map.mp h1 with ⟨⟨dq, pxy⟩, hqp, rfl⟩
  rcases List.mem_map.mp h2 with ⟨⟨xy, c⟩, hxy, rfl⟩
  obtain ⟨hx, _⟩ := hp (dq, pxy) hqp (xy, c) hxy; omega

private lemma evalPoly3_map_xyc (q x y x' scale : ℂ) (g : Nat → Nat) (p : Poly3)
    (hp : Bounded 4 0 p)
    (hg : ∀ xy, xy / 9 ≤ 4 → xy % 9 = 0 →
      x ^ (g xy / 9) * y ^ (g xy % 9) = scale * x' ^ (xy / 9)) :
    evalPoly3 q x y (p.map fun qp ↦ (qp.1, qp.2.map fun xyc ↦ (g xyc.1, xyc.2))) =
      scale * evalPoly3 q x' 1 p := by
  induction p with
  | nil => simp [evalPoly3, evalList]
  | cons hd tl ih =>
    obtain ⟨dq, pxy⟩ := hd; simp only [List.map_cons]
    have hpxy : ∀ l, BoundedXY 4 0 l →
        evalPolyXY x y (l.map fun xyc ↦ (g xyc.1, xyc.2)) = scale * evalPolyXY x' 1 l := by
      intro l; induction l with
      | nil => intro _; simp [evalPolyXY, evalList]
      | cons hd2 tl2 ih2 =>
        intro hb; obtain ⟨xy, c⟩ := hd2; obtain ⟨hx, hy0⟩ := hb (xy, c) (by simp)
        simp only [List.map_cons]
        rw [evalPolyXY_cons, ih2 fun xyc h ↦ hb xyc (by simp [h]), evalPolyXY_cons,
          show xy % 9 = 0 from by omega, pow_zero, mul_one, mul_assoc (c : ℂ),
          hg xy hx (by omega)]
        ring
    rw [evalPoly3_cons, evalPoly3_cons, ih fun qp h ↦ hp qp (by simp [h]),
      hpxy pxy (hp (dq, pxy) (by simp))]; ring

private lemma evalPoly3_shiftXY (q x y : ℂ) (hy : y ≠ 0) {p : Poly3} (hp : Bounded 4 0 p) :
    evalPoly3 q x y (shiftXY p) = y ^ 4 * evalPoly3 q (x / y) 1 p := by
  rw [shiftXY]; refine evalPoly3_map_xyc q x y (x / y) (y ^ 4)
    (fun xy ↦ xy + (4 - xy / 9)) p hp fun xy hx hy0 ↦ ?_
  have hdiv := shiftXY_div hx hy0
  have hpow : y ^ (xy / 9) * y ^ (4 - xy / 9) = y ^ 4 := by rw [← pow_add]; congr 1; omega
  rw [hdiv.1, hdiv.2, ← hpow, div_pow]; field_simp [pow_ne_zero (xy / 9) hy]

private lemma evalPoly3_toPoly3Y (q x y : ℂ) {p : Poly3} (hp : Bounded 4 0 p) :
    evalPoly3 q x y (toPoly3Y p) = evalPoly3 q y 1 p := by
  rw [toPoly3Y, evalPoly3_map_xyc q x y y 1 (· / 9) p hp fun xy hx _ ↦ by
    rw [show (xy / 9) / 9 = 0 from by omega, show (xy / 9) % 9 = xy / 9 from by omega]; simp,
    one_mul]

private lemma evalPoly3_y_eq_one (q x y : ℂ) {p : Poly3} (hp : Bounded 4 0 p) :
    evalPoly3 q x y p = evalPoly3 q x 1 p := by
  have heq : p.map (fun qp ↦ (qp.1, qp.2.map fun xyc ↦ (xyc.1, xyc.2))) = p := by simp
  conv_lhs => rw [← heq]
  rw [evalPoly3_map_xyc q x y x 1 (fun xy ↦ xy) p hp fun xy _ hy0 ↦ by simp [hy0], one_mul]

/-! ### Expression bridge from `rEntryJ` to sparse table -/

private def barSpin6 (a : Fin 6) : Fin 6 := ⟨5 - a.val, by omega⟩
private def isMidSpin6 (a : Fin 6) : Bool := decide (a = 2 ∨ a = 3)
private lemma barSpin_eq6 (a : Fin 6) : barSpin a = barSpin6 a := barSpin_def a
private lemma isMidSpin_eq6 (a : Fin 6) : isMidSpin a = isMidSpin6 a := isMidSpin_def a

private abbrev RawPoly2 := List (Nat × Nat × Int)

private noncomputable def evalRaw2 (q x : ℂ) (r : RawPoly2) : ℂ :=
  (r.map fun t ↦ (t.2.2 : ℂ) * q ^ t.1 * x ^ t.2.1).sum

private lemma evalRaw2_nil (q x : ℂ) : evalRaw2 q x [] = 0 := rfl

private lemma evalRaw2_cons (q x : ℂ) (dq dx : Nat) (c : Int) (t : RawPoly2) :
    evalRaw2 q x ((dq, dx, c) :: t) = (c : ℂ) * q ^ dq * x ^ dx + evalRaw2 q x t := rfl

private lemma evalRaw2_append (q x : ℂ) (r1 r2 : RawPoly2) :
    evalRaw2 q x (r1 ++ r2) = evalRaw2 q x r1 + evalRaw2 q x r2 := by
  simp [evalRaw2, List.map_append, List.sum_append]

private def negRaw2 (r : RawPoly2) : RawPoly2 := r.map fun t ↦ (t.1, t.2.1, -t.2.2)

private lemma evalRaw2_neg (q x : ℂ) (r : RawPoly2) :
    evalRaw2 q x (negRaw2 r) = -evalRaw2 q x r := by
  induction r with
  | nil => simp [negRaw2, evalRaw2_nil]
  | cons _ _ ih =>
    simp only [negRaw2, List.map_cons] at ih ⊢
    rw [evalRaw2_cons, ih, evalRaw2_cons, Int.cast_neg]; ring

private def mulRaw2 (r1 r2 : RawPoly2) : RawPoly2 :=
  r1.flatMap fun t1 ↦ r2.map fun t2 ↦ (t1.1 + t2.1, t1.2.1 + t2.2.1, t1.2.2 * t2.2.2)

private lemma evalRaw2_mul_single (q x : ℂ) (dq1 dx1 : Nat) (c1 : Int) (r2 : RawPoly2) :
    evalRaw2 q x (r2.map fun t2 ↦ (dq1 + t2.1, dx1 + t2.2.1, c1 * t2.2.2)) =
      (c1 : ℂ) * q ^ dq1 * x ^ dx1 * evalRaw2 q x r2 := by
  induction r2 with
  | nil => simp [evalRaw2_nil]
  | cons _ _ ih =>
    simp only [List.map_cons]
    rw [evalRaw2_cons, evalRaw2_cons, ih, pow_add, pow_add, Int.cast_mul]; ring

private lemma evalRaw2_mul (q x : ℂ) (r1 r2 : RawPoly2) :
    evalRaw2 q x (mulRaw2 r1 r2) = evalRaw2 q x r1 * evalRaw2 q x r2 := by
  induction r1 with
  | nil => simp [mulRaw2, evalRaw2_nil]
  | cons _ _ ih =>
    simp only [mulRaw2, List.flatMap_cons] at ih ⊢
    rw [evalRaw2_append, evalRaw2_mul_single, ih, evalRaw2_cons]; ring

private def powRaw2 (r : RawPoly2) : Nat → RawPoly2
  | 0 => [(0, 0, 1)]
  | n + 1 => mulRaw2 (powRaw2 r n) r

private lemma evalRaw2_pow (q x : ℂ) (r : RawPoly2) (n : Nat) :
    evalRaw2 q x (powRaw2 r n) = evalRaw2 q x r ^ n := by
  induction n with
  | zero => simp [powRaw2, evalRaw2]
  | succ n ih => simp [powRaw2, evalRaw2_mul, ih, pow_succ]

private def cR (c : Int) : RawPoly2 := [(0, 0, c)]
private def qR : RawPoly2 := [(1, 0, 1)]
private def xR : RawPoly2 := [(0, 1, 1)]
private def subR (r1 r2 : RawPoly2) : RawPoly2 := r1 ++ negRaw2 r2

private lemma evalRaw2_cR (q x : ℂ) (c : Int) : evalRaw2 q x (cR c) = (c : ℂ) := by
  simp [cR, evalRaw2]
private lemma evalRaw2_qR (q x : ℂ) : evalRaw2 q x qR = q := by simp [qR, evalRaw2]
private lemma evalRaw2_xR (q x : ℂ) : evalRaw2 q x xR = x := by simp [xR, evalRaw2]
private lemma evalRaw2_subR (q x : ℂ) (r1 r2 : RawPoly2) :
    evalRaw2 q x (subR r1 r2) = evalRaw2 q x r1 - evalRaw2 q x r2 := by
  simp [subR, evalRaw2_append, evalRaw2_neg, sub_eq_add_neg]

private def omRaw (aa cc dd : Fin 6) : RawPoly2 :=
  let q3 := powRaw2 qR 3
  let q4 := powRaw2 qR 4
  let eps := subR q4 (cR 1)
  let x2 := powRaw2 xR 2
  let f := mulRaw2 eps
    (mulRaw2 (subR x2 (cR 1)) (if cc = dd then subR xR q4 else xR ++ q4))
  if aa = 0 then mulRaw2 (if cc = dd then negRaw2 qR else qR) f
  else if aa = 5 then mulRaw2 (mulRaw2 q3 xR) f
  else if aa = 1 then mulRaw2 (if cc = dd then negRaw2 q3 else q3) f
  else if aa = 4 then mulRaw2 (mulRaw2 qR xR) f
  else []

private def p33Raw (y : RawPoly2) : RawPoly2 :=
  let q2 := powRaw2 qR 2
  let q4 := powRaw2 qR 4
  let q8 := powRaw2 qR 8
  let y2 := powRaw2 y 2
  let t1 := mulRaw2 (cR 2) (mulRaw2 q2 (mulRaw2 (subR y2 (cR 1)) (subR y2 q8)))
  let t2 := mulRaw2 (subR q8 (cR 1)) (mulRaw2 y (mulRaw2 (y ++ cR 1) (subR y q4)))
  subR t1 t2

private def p3344Raw (y : RawPoly2) : RawPoly2 :=
  let eps := subR (powRaw2 qR 4) (cR 1)
  negRaw2 (mulRaw2 (powRaw2 eps 2) (mulRaw2 y (mulRaw2 (subR y (cR 1)) (subR y (powRaw2 qR 4)))))

private def rEntryRaw (a b c d : Fin 6) : RawPoly2 :=
  let q2 := powRaw2 qR 2; let q4 := powRaw2 qR 4; let q6 := powRaw2 qR 6; let q8 := powRaw2 qR 8
  let eps := subR q4 (cR 1); let x2 := powRaw2 xR 2; let one := cR 1; let two := cR 2
  if a = c ∧ b = d then
    if a = b ∧ !isMidSpin6 a then mulRaw2 two (mulRaw2 (subR x2 q4) (subR x2 q8))
    else if a ≠ b ∧ b ≠ barSpin6 a then
      mulRaw2 two (mulRaw2 q2 (mulRaw2 (subR x2 one) (subR x2 q8)))
    else if isMidSpin6 a && isMidSpin6 b then
      if a = b then p33Raw xR else p33Raw (negRaw2 xR)
    else mulRaw2 two (mulRaw2 q4 (mulRaw2 (subR x2 q4) (subR x2 one)))
  else if !isMidSpin6 a && !isMidSpin6 b && decide (b ≠ barSpin6 a) then
    if c = b ∧ d = a then
      mulRaw2 (cR (-2)) (mulRaw2 eps (mulRaw2 (if a < b then one else x2) (subR x2 q8)))
    else []
  else if !isMidSpin6 a && isMidSpin6 b then
    let xp := if a < b then one else x2
    let cp := mulRaw2 (negRaw2 eps) (mulRaw2 xp (subR x2 q8))
    let cm := mulRaw2 (negRaw2 eps) (mulRaw2 xR (subR x2 q8))
    if c = b ∧ d = a then cp ++ cm
    else if c = barSpin6 b ∧ d = a then subR cp cm
    else []
  else if isMidSpin6 a && !isMidSpin6 b then
    let xp := if a < b then one else x2
    let cp := mulRaw2 (negRaw2 eps) (mulRaw2 xp (subR x2 q8))
    let cm := mulRaw2 (negRaw2 eps) (mulRaw2 xR (subR x2 q8))
    if c = b ∧ d = a then cp ++ cm
    else if c = b ∧ d = barSpin6 a then subR cp cm
    else []
  else if isMidSpin6 a && isMidSpin6 b then
    if isMidSpin6 c && isMidSpin6 d then
      if c = barSpin6 a ∧ d = barSpin6 b then
        if a = b then p3344Raw xR else p3344Raw (negRaw2 xR)
      else []
    else if d = barSpin6 c && !isMidSpin6 c then omRaw (barSpin6 c) b a
    else []
  else if isMidSpin6 c && isMidSpin6 d then omRaw a c d
  else if d = barSpin6 c && !isMidSpin6 c then
    if (a = 0 ∧ c = 5) ∨ (a = 4 ∧ c = 1) then
      mulRaw2 two (mulRaw2 (subR q2 one) (mulRaw2 eps
        (mulRaw2 (q6 ++ q4 ++ q2 ++ x2) (if a = 0 then one else x2))))
    else if (a = 5 ∧ c = 0) ∨ (a = 1 ∧ c = 4) then
      mulRaw2 two (mulRaw2 (subR q2 one) (mulRaw2 eps
        (mulRaw2 (q6 ++ mulRaw2 (q4 ++ q2 ++ one) x2) (if a = 5 then x2 else one))))
    else if (a = 0 ∧ c = 1) ∨ (a = 4 ∧ c = 5) then
      mulRaw2 two (mulRaw2 q6 (mulRaw2 eps (subR x2 one)))
    else if (a = 0 ∧ c = 4) ∨ (a = 1 ∧ c = 5) then
      mulRaw2 two (mulRaw2 q4 (mulRaw2 eps (subR x2 one)))
    else if (a = 5 ∧ c = 1) ∨ (a = 4 ∧ c = 0) then
      mulRaw2 two (mulRaw2 q4 (mulRaw2 x2 (mulRaw2 eps (subR x2 one))))
    else if (a = 5 ∧ c = 4) ∨ (a = 1 ∧ c = 0) then
      mulRaw2 two (mulRaw2 q2 (mulRaw2 x2 (mulRaw2 eps (subR x2 one))))
    else []
  else []

private lemma two_mul_omRaw (q x : ℂ) (aa cc dd : Fin 6) :
    2 * (let eps := q ^ 4 - 1
      let f := (1 / 2 : ℂ) * eps * (x ^ 2 - 1) * (if cc = dd then x - q ^ 4 else x + q ^ 4)
      if aa = 0 then (if cc = dd then -q else q) * f
      else if aa = 5 then q ^ 3 * x * f
      else if aa = 1 then (if cc = dd then -(q ^ 3) else q ^ 3) * f
      else if aa = 4 then q * x * f
      else 0) = evalRaw2 q x (omRaw aa cc dd) := by
  rw [omRaw]; split_ifs <;> simp only [evalRaw2_mul, evalRaw2_subR, evalRaw2_append,
    evalRaw2_neg, evalRaw2_pow, evalRaw2_cR, evalRaw2_qR, evalRaw2_xR, evalRaw2_nil,
    Int.cast_one] <;> ring

private lemma two_mul_iteR {c : Prop} [Decidable c] {a b q x : ℂ} {r1 r2 : RawPoly2}
    (h1 : 2 * a = evalRaw2 q x r1) (h2 : 2 * b = evalRaw2 q x r2) :
    2 * (if c then a else b) = evalRaw2 q x (if c then r1 else r2) := by
  split_ifs <;> assumption

private lemma two_mul_rEntryJ (q x : ℂ) (a b c d : Fin 6) :
    2 * rEntryJ q x a b c d = evalRaw2 q x (rEntryRaw a b c d) := by
  rw [rEntryJ_def]; dsimp only; simp only [barSpin_eq6, isMidSpin_eq6]; rw [rEntryRaw]; dsimp only
  repeat' (first | exact two_mul_omRaw q x _ _ _ | apply two_mul_iteR)
  all_goals
    (try split_ifs) <;> simp only [p33Raw, p3344Raw, evalRaw2_subR, evalRaw2_mul, evalRaw2_append,
      evalRaw2_neg, evalRaw2_pow, evalRaw2_cR, evalRaw2_qR, evalRaw2_xR, evalRaw2_nil,
      Int.cast_ofNat, Int.cast_one] <;> ring

private def insertTerm3 (dq dx : Nat) (c : Int) (p : Poly3) : Poly3 :=
  if c == 0 then p else addPoly3 p [(dq, [(dx * 9, c)])]

private def packRaw2 (r : RawPoly2) : Poly3 :=
  r.foldl (fun acc t ↦ insertTerm3 t.1 t.2.1 t.2.2 acc) []

private lemma evalPoly3_packRaw2 (q x : ℂ) (r : RawPoly2) :
    evalPoly3 q x 1 (packRaw2 r) = evalRaw2 q x r := by
  suffices h : ∀ acc, evalPoly3 q x 1 (r.foldl (fun a t ↦ insertTerm3 t.1 t.2.1 t.2.2 a) acc) =
      evalPoly3 q x 1 acc + evalRaw2 q x r by
    simpa [packRaw2, evalPoly3, evalList] using h []
  induction r with
  | nil => intro acc; simp [evalRaw2_nil]
  | cons hd tl ih =>
    intro acc; rcases hd with ⟨dq, dx, c⟩; simp only [List.foldl_cons]; rw [ih]
    rw [insertTerm3]; split_ifs with hc
    · simp [beq_iff_eq.mp hc, evalRaw2_cons]
    · rw [evalPoly3_add, evalPoly3_cons, evalPolyXY_cons, show (dx * 9) / 9 = dx from by omega,
        show (dx * 9) % 9 = 0 from by omega]
      simp [evalPoly3, evalPolyXY, evalList, evalRaw2_cons]; ring

/-! ### Sparse 3-site row engine and precomputed `R_J` table -/

private abbrev Row := List (Nat × Poly3)
private def rowL1 (r : Row) : Nat := (r.map fun sp ↦ poly3L1 sp.2).sum

private def evalRow {R : Type*} [CommRing R] (q x y : R) (r : Row) (t : Nat) : R :=
  evalList (fun s p ↦ if s = t then evalPoly3 q x y p else 0) r

private lemma evalRow_cons {R : Type*} [CommRing R] (q x y : R) (s : Nat) (p : Poly3)
    (r : Row) (t : Nat) :
    evalRow q x y ((s, p) :: r) t =
      (if s = t then evalPoly3 q x y p else 0) + evalRow q x y r t := rfl

private def lookupRowPoly : Row → Nat → Poly3
  | [], _ => []
  | (s, p) :: rest, t => if s == t then p else lookupRowPoly rest t

private lemma evalRow_eq_lookup {R : Type*} [CommRing R] (q x y : R) (r : Row)
    (hnodup : (r.map Prod.fst).Nodup) (t : Nat) :
    evalRow q x y r t = evalPoly3 q x y (lookupRowPoly r t) := by
  have hz : ∀ (r' : Row), t ∉ r'.map Prod.fst → evalRow q x y r' t = 0 := by
    intro r' ht; induction r' with
    | nil => rfl
    | cons _ _ ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at ht
      rw [evalRow_cons, ite_eq_right_iff.mpr fun h ↦ absurd h.symm ht.1, ih ht.2, zero_add]
  induction r with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨s, p⟩ := hd; simp only [List.map_cons, List.nodup_cons] at hnodup
    rw [evalRow_cons, lookupRowPoly]; by_cases hst : s = t
    · subst hst; simp [hz tl hnodup.1]
    · simp [hst, ih hnodup.2]

private abbrev pD0 : Poly3 := [(0, [(36, 2)]), (4, [(18, -2)]), (8, [(18, -2)]), (12, [(0, 2)])]
private abbrev pD1 : Poly3 := [(0, [(18, 2)]), (4, [(18, -2)]), (8, [(0, -2)]), (12, [(0, 2)])]
private abbrev pD2 : Poly3 := [(0, [(36, 2)]), (4, [(36, -2)]), (8, [(18, -2)]), (12, [(18, 2)])]
private abbrev pF2 : Poly3 := [(2, [(18, -2), (36, 2)]), (10, [(0, 2), (18, -2)])]
private abbrev pF4a : Poly3 := [(4, [(18, -2), (36, 2)]), (8, [(0, 2), (18, -2)])]
private abbrev pF4b : Poly3 := [(4, [(0, 2), (18, -2)]), (8, [(0, -2), (18, 2)])]
private abbrev pF4c : Poly3 := [(4, [(18, 2), (36, -2)]), (8, [(18, -2), (36, 2)])]
private abbrev pF2c : Poly3 := [(2, [(18, 2), (36, -2)]), (6, [(18, -2), (36, 2)])]
private abbrev pF6a : Poly3 := [(6, [(0, 2), (18, -2)]), (10, [(0, -2), (18, 2)])]
private abbrev pM0a : Poly3 := [(0, [(18, 1), (27, 1)]), (4, [(18, -1), (27, -1)]),
  (8, [(0, -1), (9, -1)]), (12, [(0, 1), (9, 1)])]
private abbrev pM0b : Poly3 := [(0, [(18, 1), (27, -1)]), (4, [(18, -1), (27, 1)]),
  (8, [(0, -1), (9, 1)]), (12, [(0, 1), (9, -1)])]
private abbrev pM1a : Poly3 := [(0, [(27, 1), (36, 1)]), (4, [(27, -1), (36, -1)]),
  (8, [(9, -1), (18, -1)]), (12, [(9, 1), (18, 1)])]
private abbrev pM1b : Poly3 := [(0, [(27, -1), (36, 1)]), (4, [(27, 1), (36, -1)]),
  (8, [(9, 1), (18, -1)]), (12, [(9, -1), (18, 1)])]
private abbrev pO0a : Poly3 := [(1, [(9, -1), (27, 1)]),
  (5, [(0, 1), (9, 1), (18, -1), (27, -1)]), (9, [(0, -1), (18, 1)])]
private abbrev pO0b : Poly3 := [(1, [(9, 1), (27, -1)]),
  (5, [(0, 1), (9, -1), (18, -1), (27, 1)]), (9, [(0, -1), (18, 1)])]
private abbrev pO1a : Poly3 := [(3, [(9, -1), (27, 1)]),
  (7, [(0, 1), (9, 1), (18, -1), (27, -1)]), (11, [(0, -1), (18, 1)])]
private abbrev pO1b : Poly3 := [(3, [(9, 1), (27, -1)]),
  (7, [(0, 1), (9, -1), (18, -1), (27, 1)]), (11, [(0, -1), (18, 1)])]
private abbrev pO2a : Poly3 := [(1, [(18, 1), (36, -1)]),
  (5, [(9, -1), (18, -1), (27, 1), (36, 1)]), (9, [(9, 1), (27, -1)])]
private abbrev pO2b : Poly3 := [(1, [(18, 1), (36, -1)]),
  (5, [(9, 1), (18, -1), (27, -1), (36, 1)]), (9, [(9, -1), (27, 1)])]
private abbrev pO3a : Poly3 := [(3, [(18, 1), (36, -1)]),
  (7, [(9, -1), (18, -1), (27, 1), (36, 1)]), (11, [(9, 1), (27, -1)])]
private abbrev pO3b : Poly3 := [(3, [(18, 1), (36, -1)]),
  (7, [(9, 1), (18, -1), (27, -1), (36, 1)]), (11, [(9, -1), (27, 1)])]
private abbrev pMid2A : Poly3 := [(0, [(18, 1), (27, 1)]), (2, [(18, -2), (36, 2)]),
  (4, [(9, -1), (18, -1)]), (8, [(18, -1), (27, -1)]), (10, [(0, 2), (18, -2)]),
  (12, [(9, 1), (18, 1)])]
private abbrev pMid2B : Poly3 := [(0, [(18, 1), (27, -1)]),
  (4, [(9, -1), (18, -1), (27, 2)]), (8, [(9, 2), (18, -1), (27, -1)]), (12, [(9, -1), (18, 1)])]
private abbrev pMid3A : Poly3 := [(0, [(18, 1), (27, -1)]), (2, [(18, -2), (36, 2)]),
  (4, [(9, 1), (18, -1)]), (8, [(18, -1), (27, 1)]), (10, [(0, 2), (18, -2)]),
  (12, [(9, -1), (18, 1)])]
private abbrev pMid3B : Poly3 := [(0, [(18, 1), (27, 1)]),
  (4, [(9, 1), (18, -1), (27, -2)]), (8, [(9, -2), (18, -1), (27, 1)]), (12, [(9, 1), (18, 1)])]

private def rOutRow0 : Nat → Row
  | 0 => [(0, pD0)]
  | 1 => [(1, pF2), (6, pD1)]
  | 2 => [(2, pF2), (12, pM0a), (18, pM0b)]
  | 3 => [(3, pF2), (12, pM0b), (18, pM0a)]
  | 4 => [(4, pF2), (24, pD1)]
  | _ => [(5, pF4a), (10, pF6a), (14, pO0a), (15, pO0b), (20, pO0b), (21, pO0a), (25, pF4b),
      (30, [(0, [(18, 2)]), (2, [(0, 2), (18, -2)]), (4, [(18, -2)]), (6, [(0, -2), (18, 2)]),
        (8, [(0, -2)]), (12, [(0, 2)])])]

private def rOutRow1 : Nat → Row
  | 0 => [(1, pD2), (6, pF2)]
  | 1 => [(7, pD0)]
  | 2 => [(8, pF2), (13, pM0a), (19, pM0b)]
  | 3 => [(9, pF2), (13, pM0b), (19, pM0a)]
  | 4 => [(5, pF2c), (10, pF4a), (14, pO1a), (15, pO1b), (20, pO1b), (21, pO1a),
      (25, [(0, [(18, 2)]), (4, [(18, -2)]), (6, [(0, 2), (18, -2)]), (8, [(0, -2)]),
        (10, [(0, -2), (18, 2)]), (12, [(0, 2)])]), (30, pF4b)]
  | _ => [(11, pF2), (31, pD1)]

private def rOutRow2 : Nat → Row
  | 0 => [(2, pM1a), (3, pM1b), (12, pF2)]
  | 1 => [(8, pM1a), (9, pM1b), (13, pF2)]
  | 2 => [(5, pO3a), (10, pO2a), (14, pMid2A), (21, pMid2B), (25, pO1a), (30, pO0a)]
  | 3 => [(5, pO3b), (10, pO2b), (15, pMid3A), (20, pMid3B), (25, pO1b), (30, pO0b)]
  | 4 => [(16, pF2), (26, pM0a), (27, pM0b)]
  | _ => [(17, pF2), (32, pM0a), (33, pM0b)]

private def rOutRow3 : Nat → Row
  | 0 => [(2, pM1b), (3, pM1a), (18, pF2)]
  | 1 => [(8, pM1b), (9, pM1a), (19, pF2)]
  | 2 => [(5, pO3b), (10, pO2b), (15, pMid3B), (20, pMid3A), (25, pO1b), (30, pO0b)]
  | 3 => [(5, pO3a), (10, pO2a), (14, pMid2B), (21, pMid2A), (25, pO1a), (30, pO0a)]
  | 4 => [(22, pF2), (26, pM0b), (27, pM0a)]
  | _ => [(23, pF2), (32, pM0b), (33, pM0a)]

private def rOutRow4 : Nat → Row
  | 0 => [(4, pD2), (24, pF2)]
  | 1 => [(5, pF4c), (10, [(0, [(36, 2)]), (2, [(18, 2), (36, -2)]), (4, [(36, -2)]),
      (6, [(18, -2), (36, 2)]), (8, [(18, -2)]), (12, [(18, 2)])]), (14, pO2a), (15, pO2b),
      (20, pO2b), (21, pO2a), (25, pF4a), (30, pF6a)]
  | 2 => [(16, pM1a), (22, pM1b), (26, pF2)]
  | 3 => [(16, pM1b), (22, pM1a), (27, pF2)]
  | 4 => [(28, pD0)]
  | _ => [(29, pF2), (34, pD1)]

private def rOutRow5 : Nat → Row
  | 0 => [(5, [(0, [(36, 2)]), (4, [(36, -2)]), (6, [(18, 2), (36, -2)]), (8, [(18, -2)]),
      (10, [(18, -2), (36, 2)]), (12, [(18, 2)])]), (10, pF4c), (14, pO3a), (15, pO3b),
      (20, pO3b), (21, pO3a), (25, pF2c), (30, pF4a)]
  | 1 => [(11, pD2), (31, pF2)]
  | 2 => [(17, pM1a), (23, pM1b), (32, pF2)]
  | 3 => [(17, pM1b), (23, pM1a), (33, pF2)]
  | 4 => [(29, pD2), (34, pF2)]
  | _ => [(35, pD0)]

private def rOutTable (idx : Nat) : Row :=
  if idx < 6 then rOutRow0 idx else if idx < 12 then rOutRow1 (idx - 6)
  else if idx < 18 then rOutRow2 (idx - 12) else if idx < 24 then rOutRow3 (idx - 18)
  else if idx < 30 then rOutRow4 (idx - 24) else rOutRow5 (idx - 30)

private lemma rOutTable_nodup_lt36 :
    ∀ idx : Fin 36,
      (rOutTable idx.val).all (fun sp ↦
        decide (sp.1 < 36) && boundedQB 12 sp.2 && boundedB 4 0 sp.2) = true ∧
      rowL1 (rOutTable idx.val) ≤ 72 ∧
      ((rOutTable idx.val).map Prod.fst).Nodup := by
  decide

private lemma rOutTable_all_mem (a b : Fin 6) {cd : Nat} {p : Poly3}
    (hmem : (cd, p) ∈ rOutTable (a.val * 6 + b.val)) :
    cd < 36 ∧ BoundedQ 12 p ∧ Bounded 4 0 p := by
  have h1 := (rOutTable_nodup_lt36 ⟨a.val * 6 + b.val, by omega⟩).1
  rw [List.all_eq_true] at h1; have hm := h1 (cd, p) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, boundedQB_iff, boundedB_iff] at hm
  exact ⟨hm.1.1, hm.1.2, hm.2⟩

private def checkSlice (a : Fin 6) : Bool :=
  (List.finRange 6).all fun b ↦ (List.finRange 6).all fun c ↦ (List.finRange 6).all fun d ↦
    lookupRowPoly (rOutTable (a.val * 6 + b.val)) (c.val * 6 + d.val) ==
      packRaw2 (rEntryRaw a b c d)

private lemma checkSlice_0 : checkSlice 0 = true := by decide
private lemma checkSlice_1 : checkSlice 1 = true := by decide
private lemma checkSlice_2 : checkSlice 2 = true := by decide
private lemma checkSlice_3 : checkSlice 3 = true := by decide
private lemma checkSlice_4 : checkSlice 4 = true := by decide
private lemma checkSlice_5 : checkSlice 5 = true := by decide

private lemma checkSlice_all : ∀ a : Fin 6, checkSlice a = true
  | ⟨0, _⟩ => checkSlice_0 | ⟨1, _⟩ => checkSlice_1 | ⟨2, _⟩ => checkSlice_2
  | ⟨3, _⟩ => checkSlice_3 | ⟨4, _⟩ => checkSlice_4 | ⟨5, _⟩ => checkSlice_5

private lemma evalRow_rOutTable (q x : ℂ) (a b c d : Fin 6) :
    evalRow q x 1 (rOutTable (a.val * 6 + b.val)) (c.val * 6 + d.val) =
      2 * rEntryJ q x a b c d := by
  have hs := checkSlice_all a
  simp only [checkSlice, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hs
  rw [evalRow_eq_lookup q x 1 _ (rOutTable_nodup_lt36 ⟨a.val * 6 + b.val, by omega⟩).2.2 _,
    hs b c d, evalPoly3_packRaw2, two_mul_rEntryJ]

private def trans12 (s : Nat) : Row :=
  (rOutTable (s / 6)).map fun sp ↦ (sp.1 * 6 + s % 6, shiftXY sp.2)

private def trans13 (s : Nat) : Row :=
  let b := (s / 6) % 6
  (rOutTable ((s / 36) * 6 + s % 6)).map fun sp ↦ ((sp.1 / 6) * 36 + b * 6 + sp.1 % 6, sp.2)

private def trans23 (s : Nat) : Row :=
  (rOutTable (s % 36)).map fun sp ↦ ((s / 36) * 36 + sp.1, toPoly3Y sp.2)

private def RowSpec (dqMax dxMax dyMax : Nat) (r : Row) : Prop :=
  ∀ sp ∈ r, sp.1 < 216 ∧ BoundedQ dqMax sp.2 ∧ Bounded dxMax dyMax sp.2

private lemma rowSpec_trans12 {s : Nat} (hs : s < 216) : RowSpec 12 4 4 (trans12 s) := by
  rintro sp hsp; rcases List.mem_map.mp hsp with ⟨⟨cd, p⟩, hmem, rfl⟩
  rw [show s / 6 = (s / 36) * 6 + (s / 6) % 6 from by omega] at hmem
  obtain ⟨_, hq, hp⟩ := rOutTable_all_mem ⟨s / 36, by omega⟩ ⟨(s / 6) % 6, by omega⟩ hmem
  exact ⟨by omega, boundedQ_map_xy _ hq, bounded_shiftXY hp⟩

private lemma rowSpec_trans13 {s : Nat} (hs : s < 216) : RowSpec 12 4 0 (trans13 s) := by
  rintro sp hsp; rcases List.mem_map.mp hsp with ⟨⟨df, p⟩, hmem, rfl⟩
  obtain ⟨_, hq, hp⟩ := rOutTable_all_mem ⟨s / 36, by omega⟩ ⟨s % 6, by omega⟩ hmem
  exact ⟨by omega, hq, hp⟩

private lemma rowSpec_trans23 {s : Nat} (hs : s < 216) : RowSpec 12 0 4 (trans23 s) := by
  rintro sp hsp; rcases List.mem_map.mp hsp with ⟨⟨ef, p⟩, hmem, rfl⟩
  rw [show s % 36 = ((s / 6) % 6) * 6 + s % 6 from by omega] at hmem
  obtain ⟨_, hq, hp⟩ := rOutTable_all_mem ⟨(s / 6) % 6, by omega⟩ ⟨s % 6, by omega⟩ hmem
  exact ⟨by omega, boundedQ_map_xy _ hq, bounded_toPoly3Y hp⟩

private lemma rowL1_trans12 {s : Nat} (hs : s < 216) : rowL1 (trans12 s) ≤ 72 := by
  simp only [rowL1, trans12, poly3L1, shiftXY, polyXYL1, List.map_map, Function.comp_def]
  exact (rOutTable_nodup_lt36 ⟨s / 6, by omega⟩).2.1

private lemma rowL1_trans13 {s : Nat} (hs : s < 216) : rowL1 (trans13 s) ≤ 72 := by
  simp only [rowL1, trans13, List.map_map, Function.comp_def]
  exact (rOutTable_nodup_lt36 ⟨(s / 36) * 6 + s % 6, by omega⟩).2.1

private lemma rowL1_trans23 (s : Nat) : rowL1 (trans23 s) ≤ 72 := by
  simp only [rowL1, trans23, poly3L1, toPoly3Y, polyXYL1, List.map_map, Function.comp_def]
  exact (rOutTable_nodup_lt36 ⟨s % 36, by omega⟩).2.1

private def enc3 (a b c : Fin 6) : Nat := a.val * 36 + b.val * 6 + c.val

private lemma evalRow_map_scale (q x y x' scale : ℂ) (r : Row)
    (hr : ∀ sp ∈ r, sp.1 < 36 ∧ Bounded 4 0 sp.2) (f : Nat → Nat) (g : Poly3 → Poly3)
    (t t0 : Nat) (cond : Prop) [Decidable cond]
    (hiff : ∀ cd < 36, f cd = t ↔ cd = t0 ∧ cond)
    (hg : ∀ p, Bounded 4 0 p → evalPoly3 q x y (g p) = scale * evalPoly3 q x' 1 p) :
    evalRow q x y (r.map fun sp ↦ (f sp.1, g sp.2)) t =
      if cond then scale * evalRow q x' 1 r t0 else 0 := by
  induction r with
  | nil => simp [evalRow, evalList]
  | cons hd tl ih =>
    obtain ⟨cd, p⟩ := hd; obtain ⟨hcd, hp⟩ := hr (cd, p) (by simp)
    simp only [List.map_cons]
    rw [evalRow_cons, ih fun sp h ↦ hr sp (by simp [h]), evalRow_cons, hg p hp]
    simp only [hiff cd hcd]; split_ifs <;> simp_all; ring

private lemma evalRow_trans12 (q x y : ℂ) (hy : y ≠ 0) (a b c d e f : Fin 6) :
    evalRow q x y (trans12 (enc3 a b c)) (enc3 d e f) =
      (2 * y ^ 4) * op12 (rMatJ q (x / y)) (a, b, c) (d, e, f) := by
  rw [trans12, show enc3 a b c / 6 = a.val * 6 + b.val from by simp [enc3]; omega,
    show enc3 a b c % 6 = c.val from by simp [enc3]; omega,
    evalRow_map_scale q x y (x / y) (y ^ 4) _
      (fun _ h ↦ let hm := rOutTable_all_mem a b h; ⟨hm.1, hm.2.2⟩)
      (fun cd ↦ cd * 6 + c.val) shiftXY (enc3 d e f) (d.val * 6 + e.val) (c = f)
      (fun _ _ ↦ by simp only [enc3, Fin.ext_iff]; omega)
      (fun _ hp ↦ evalPoly3_shiftXY q x y hy hp), evalRow_rOutTable]
  simp only [op12_apply, rMatJ_apply]; split_ifs <;> ring

private lemma evalRow_trans13 (q x y : ℂ) (a b c d e f : Fin 6) :
    evalRow q x y (trans13 (enc3 a b c)) (enc3 d e f) =
      2 * op13 (rMatJ q x) (a, b, c) (d, e, f) := by
  rw [trans13, show (enc3 a b c / 6) % 6 = b.val from by simp [enc3]; omega,
    show (enc3 a b c / 36) * 6 + enc3 a b c % 6 = a.val * 6 + c.val from by simp [enc3]; omega,
    show ((rOutTable (a.val * 6 + c.val)).map fun sp ↦
        ((sp.1 / 6) * 36 + b.val * 6 + sp.1 % 6, sp.2)) =
      (rOutTable (a.val * 6 + c.val)).map fun sp ↦
        ((sp.1 / 6) * 36 + b.val * 6 + sp.1 % 6, id sp.2) from rfl,
    evalRow_map_scale q x y x 1 _ (fun _ h ↦ let hm := rOutTable_all_mem a c h; ⟨hm.1, hm.2.2⟩)
      (fun df ↦ (df / 6) * 36 + b.val * 6 + df % 6) id (enc3 d e f) (d.val * 6 + f.val) (b = e)
      (fun _ _ ↦ by simp only [enc3, Fin.ext_iff]; omega)
      (fun _ hp ↦ by simpa using evalPoly3_y_eq_one q x y hp), evalRow_rOutTable]
  simp only [op13_apply, rMatJ_apply]; split_ifs <;> ring

private lemma evalRow_trans23 (q x y : ℂ) (a b c d e f : Fin 6) :
    evalRow q x y (trans23 (enc3 a b c)) (enc3 d e f) =
      2 * op23 (rMatJ q y) (a, b, c) (d, e, f) := by
  rw [trans23, show enc3 a b c / 36 = a.val from by simp [enc3]; omega,
    show enc3 a b c % 36 = b.val * 6 + c.val from by simp [enc3]; omega,
    evalRow_map_scale q x y y 1 _ (fun _ h ↦ let hm := rOutTable_all_mem b c h; ⟨hm.1, hm.2.2⟩)
      (fun ef ↦ a.val * 36 + ef) toPoly3Y (enc3 d e f) (e.val * 6 + f.val) (a = d)
      (fun _ _ ↦ by simp only [enc3, Fin.ext_iff]; omega)
      (fun _ hp ↦ by simpa using evalPoly3_toPoly3Y q x y hp), evalRow_rOutTable]
  simp only [op23_apply, rMatJ_apply]; split_ifs <;> ring

private def enc3Equiv : Fin 6 × Fin 6 × Fin 6 ≃ Fin 216 where
  toFun p := ⟨enc3 p.1 p.2.1 p.2.2, by simp [enc3]; omega⟩
  invFun s := (⟨s.val / 36, by omega⟩, ⟨(s.val / 6) % 6, by omega⟩, ⟨s.val % 6, by omega⟩)
  left_inv p := by ext <;> simp [enc3] <;> omega
  right_inv s := by ext; simp [enc3]; omega

private lemma sum_range_216_eq {M : Type*} [AddCommMonoid M] (f : Nat → M) :
    (∑ s ∈ Finset.range 216, f s) = ∑ p : Fin 6 × Fin 6 × Fin 6, f (enc3 p.1 p.2.1 p.2.2) := by
  rw [← Fin.sum_univ_eq_sum_range]; symm
  exact Fintype.sum_equiv enc3Equiv _ (fun s ↦ f s.val) fun _ ↦ rfl

/-! ### Packed polynomial functions `PolyF` and `L¹` bounds -/

private def BoundedF (dqMax dxMax dyMax : Nat) (f : Nat → Int) : Prop :=
  ∀ k, f k ≠ 0 → k < 2997 ∧ k / 81 ≤ dqMax ∧ (k / 9) % 9 ≤ dxMax ∧ k % 9 ≤ dyMax

private def evalPolyF {R : Type*} [CommRing R] (q x y : R) (f : Nat → Int) : R :=
  ∑ k ∈ Finset.range 2997, (f k : R) * q ^ (k / 81) * x ^ ((k / 9) % 9) * y ^ (k % 9)

private lemma evalPolyF_add {R : Type*} [CommRing R] (q x y : R) (f g : Nat → Int) :
    evalPolyF q x y (fun k ↦ f k + g k) = evalPolyF q x y f + evalPolyF q x y g := by
  simp only [evalPolyF, Int.cast_add, add_mul, Finset.sum_add_distrib]

private lemma evalPolyF_single {R : Type*} [CommRing R] (q x y : R)
    {k0 : Nat} (hk0 : k0 < 2997) (c : Int) :
    evalPolyF q x y (fun k ↦ if k = k0 then c else 0) =
      (c : R) * q ^ (k0 / 81) * x ^ ((k0 / 9) % 9) * y ^ (k0 % 9) := by
  rw [evalPolyF, Finset.sum_eq_single k0 (fun k _ hne ↦ by simp [hne])
    (fun hm ↦ absurd (Finset.mem_range.mpr hk0) hm)]; simp

private def polyXYToF (dq : Nat) (pxy : PolyXY) (k : Nat) : Int :=
  (pxy.map fun xyc ↦ if k = dq * 81 + xyc.1 then xyc.2 else 0).sum

private def poly3ToF (p : Poly3) (k : Nat) : Int :=
  (p.map fun qp ↦ polyXYToF qp.1 qp.2 k).sum

private def rowToF (r : Row) (t k : Nat) : Int :=
  (r.map fun sp ↦ if sp.1 = t then poly3ToF sp.2 k else 0).sum

private lemma list_map_sum_ne_zero {α : Type} {f : α → Int} {l : List α}
    (h : (l.map f).sum ≠ 0) : ∃ x ∈ l, f x ≠ 0 := by
  by_contra hnone; push Not at hnone; apply h
  exact List.sum_eq_zero fun y hy ↦ by
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hnone x hx

private lemma boundedF_poly3ToF {dqMax dxMax dyMax : Nat}
    (hdqm : dqMax ≤ 36) (hdx : dxMax ≤ 8) (hdy : dyMax ≤ 8)
    {p : Poly3} (hq : BoundedQ dqMax p) (hb : Bounded dxMax dyMax p) :
    BoundedF dqMax dxMax dyMax (poly3ToF p) := by
  intro k hk; obtain ⟨⟨dq, pxy⟩, hqp, hc⟩ := list_map_sum_ne_zero hk
  obtain ⟨⟨xy, c⟩, hxy, hxyc⟩ := list_map_sum_ne_zero hc
  have hk0 : k = dq * 81 + xy := by by_contra hne; apply hxyc; simp [hne]
  have := hq (dq, pxy) hqp; obtain ⟨_, _⟩ := hb (dq, pxy) hqp (xy, c) hxy; subst hk0; omega

private lemma boundedF_rowToF {dqMax dxMax dyMax : Nat}
    (hdq : dqMax ≤ 36) (hdx : dxMax ≤ 8) (hdy : dyMax ≤ 8)
    {r : Row} (hr : RowSpec dqMax dxMax dyMax r) (t : Nat) :
    BoundedF dqMax dxMax dyMax (rowToF r t) := by
  intro k hk; obtain ⟨⟨s, p⟩, hmem, hc⟩ := list_map_sum_ne_zero hk
  exact boundedF_poly3ToF hdq hdx hdy (hr (s, p) hmem).2.1 (hr (s, p) hmem).2.2 k
    (fun h0 ↦ hc (by simp [h0]))

private lemma evalPolyF_polyXYToF {R : Type*} [CommRing R] (q x y : R) {dq : Nat}
    (hdq : dq ≤ 36) {pxy : PolyXY} (hb : BoundedXY 8 8 pxy) :
    evalPolyF q x y (polyXYToF dq pxy) = q ^ dq * evalPolyXY x y pxy := by
  induction pxy with
  | nil => simp [polyXYToF, evalPolyF, evalPolyXY, evalList]
  | cons hd tl ih =>
    obtain ⟨xy, c⟩ := hd; obtain ⟨_, _⟩ := hb (xy, c) (by simp)
    rw [show polyXYToF dq ((xy, c) :: tl) =
        fun k ↦ (if k = dq * 81 + xy then c else 0) + polyXYToF dq tl k from rfl,
      evalPolyF_add, evalPolyF_single q x y (by omega) c, ih fun xyc h ↦ hb xyc (by simp [h]),
      show (dq * 81 + xy) / 81 = dq from by omega,
      show ((dq * 81 + xy) / 9) % 9 = xy / 9 from by omega,
      show (dq * 81 + xy) % 9 = xy % 9 from by omega, evalPolyXY_cons]; ring

private lemma evalPolyF_poly3ToF {R : Type*} [CommRing R] (q x y : R)
    {dqMax dxMax dyMax : Nat} (hdq : dqMax ≤ 36) (hdx : dxMax ≤ 8)
    {p : Poly3} (hq : BoundedQ dqMax p) (hb : Bounded dxMax dyMax p) :
    evalPolyF q x y (poly3ToF p) = evalPoly3 q x y p := by
  induction p with
  | nil => simp [poly3ToF, evalPolyF, evalPoly3, evalList]
  | cons hd tl ih =>
    obtain ⟨dq, pxy⟩ := hd
    have hb8 : BoundedXY 8 8 pxy := fun xyc h ↦ by
      obtain ⟨_, _⟩ := hb (dq, pxy) (by simp) xyc h; exact ⟨by omega, by omega⟩
    rw [show poly3ToF ((dq, pxy) :: tl) = fun k ↦ polyXYToF dq pxy k + poly3ToF tl k from rfl,
      evalPolyF_add, evalPolyF_polyXYToF q x y (Nat.le_trans (hq (dq, pxy) (by simp)) hdq) hb8,
      ih (fun qp h ↦ hq qp (by simp [h])) (fun qp h ↦ hb qp (by simp [h])), evalPoly3_cons]

private lemma evalPolyF_rowToF {R : Type*} [CommRing R] (q x y : R)
    {dqMax dxMax dyMax : Nat} (hdq : dqMax ≤ 36) (hdx : dxMax ≤ 8)
    {r : Row} (hr : RowSpec dqMax dxMax dyMax r) (t : Nat) :
    evalPolyF q x y (rowToF r t) = evalRow q x y r t := by
  induction r with
  | nil => simp [rowToF, evalPolyF, evalRow, evalList]
  | cons hd tl ih =>
    obtain ⟨s, p⟩ := hd
    rw [show rowToF ((s, p) :: tl) t =
        fun k ↦ (if s = t then poly3ToF p k else 0) + rowToF tl t k from rfl,
      evalPolyF_add, ih fun sp h ↦ hr sp (by simp [h]), evalRow_cons]
    by_cases hst : s = t
    · simp [hst, evalPolyF_poly3ToF q x y hdq hdx (hr (s, p) (by simp)).2.1
        (hr (s, p) (by simp)).2.2]
    · simp [hst, evalPolyF]

private def mulF (f g : Nat → Int) (k : Nat) : Int :=
  ∑ j ∈ Finset.range (k + 1), f j * g (k - j)

private lemma boundedF_mul {dq1 dx1 dy1 dq2 dx2 dy2 : Nat}
    (hdq : dq1 + dq2 ≤ 36) (hdx : dx1 + dx2 ≤ 8) (hdy : dy1 + dy2 ≤ 8)
    {f g : Nat → Int} (hf : BoundedF dq1 dx1 dy1 f) (hg : BoundedF dq2 dx2 dy2 g) :
    BoundedF (dq1 + dq2) (dx1 + dx2) (dy1 + dy2) (mulF f g) := by
  intro k hk; by_contra hnot; apply hk
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjle : j ≤ k := by have := Finset.mem_range.mp hj; omega
  by_cases hfj : f j = 0; · simp [hfj]
  by_cases hgm : g (k - j) = 0; · simp [hgm]
  exfalso; apply hnot
  obtain ⟨_, _, _, _⟩ := hf j hfj; obtain ⟨_, _, _, _⟩ := hg (k - j) hgm; omega

private lemma sum_range_cauchy {M : Type*} [AddCommMonoid M] (N : Nat) (h : Nat → Nat → M)
    (hh : ∀ j m, N ≤ j + m → h j m = 0) :
    (∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (k + 1), h j (k - j)) =
      ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range N, h j m := by
  have h1 : ∀ k ∈ Finset.range N, (∑ j ∈ Finset.range (k + 1), h j (k - j)) =
      ∑ j ∈ Finset.range N, (if j ≤ k then h j (k - j) else 0) := fun k hk ↦ by
    have hkN : k < N := Finset.mem_range.mp hk
    conv_rhs => rw [show N = (k + 1) + (N - (k + 1)) from by omega, Finset.sum_range_add]
    rw [Finset.sum_congr rfl (fun j hj ↦ ite_eq_left_iff.mpr fun hle ↦
        absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hle),
      Finset.sum_eq_zero (fun _ _ ↦ ite_eq_right_iff.mpr fun hle ↦ by omega), add_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjN : j < N := Finset.mem_range.mp hj
  conv_lhs => rw [show N = j + (N - j) from by omega, Finset.sum_range_add]
  conv_rhs => rw [show N = (N - j) + j from by omega, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (fun _ hi ↦ ite_eq_right_iff.mpr fun hle ↦
      absurd hle (Nat.not_le_of_lt (Finset.mem_range.mp hi))), zero_add,
    Finset.sum_congr rfl (fun _ _ ↦ by
      rw [ite_eq_left_iff.mpr fun hle ↦ absurd (Nat.le_add_right _ _) hle,
        Nat.add_sub_cancel_left]),
    Finset.sum_eq_zero (fun i _ ↦ hh j ((N - j) + i) (by omega)), add_zero]

private lemma evalPolyF_mul {R : Type*} [CommRing R] (q x y : R)
    {dq1 dx1 dy1 dq2 dx2 dy2 : Nat}
    (hdq : dq1 + dq2 ≤ 36) (hdx : dx1 + dx2 ≤ 8) (hdy : dy1 + dy2 ≤ 8)
    {f g : Nat → Int} (hf : BoundedF dq1 dx1 dy1 f) (hg : BoundedF dq2 dx2 dy2 g) :
    evalPolyF q x y (mulF f g) = evalPolyF q x y f * evalPolyF q x y g := by
  let M : Nat → R := fun k ↦ q ^ (k / 81) * x ^ ((k / 9) % 9) * y ^ (k % 9)
  have hM : ∀ j m, f j ≠ 0 → g m ≠ 0 → j + m < 2997 ∧ M (j + m) = M j * M m :=
    fun j m hfj hgm ↦ by
      obtain ⟨_, _, _, _⟩ := hf j hfj; obtain ⟨_, _, _, _⟩ := hg m hgm
      refine ⟨by omega, ?_⟩
      dsimp only [M]; rw [show (j + m) / 81 = j / 81 + m / 81 from by omega,
        show ((j + m) / 9) % 9 = (j / 9) % 9 + (m / 9) % 9 from by omega,
        show (j + m) % 9 = j % 9 + m % 9 from by omega, pow_add, pow_add, pow_add]; ring
  let h : Nat → Nat → R := fun j m ↦ ((f j : R) * M j) * ((g m : R) * M m)
  have hlhs : evalPolyF q x y (mulF f g) =
      ∑ k ∈ Finset.range 2997, ∑ j ∈ Finset.range (k + 1), h j (k - j) := by
    simp only [evalPolyF, mulF, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hfj : f j = 0; · simp [h, hfj]
    by_cases hgm : g (k - j) = 0; · simp [h, hgm]
    have hmk := (hM j (k - j) hfj hgm).2; rw [Nat.add_sub_of_le hjle] at hmk
    dsimp only [h]; rw [Int.cast_mul, mul_assoc ((f j : R) * (g (k - j) : R)),
      mul_assoc ((f j : R) * (g (k - j) : R))]
    change (f j : R) * (g (k - j) : R) * M k = _; rw [hmk]; ring
  rw [hlhs, sum_range_cauchy 2997 h fun j m _ ↦ by
    by_cases hfj : f j = 0; · simp [h, hfj]
    by_cases hgm : g m = 0; · simp [h, hgm]
    exact absurd (hM j m hfj hgm).1 (by omega), ← Finset.sum_mul_sum]
  exact congrArg₂ (· * ·) (Finset.sum_congr rfl fun _ _ ↦ by dsimp only [M]; ring)
    (Finset.sum_congr rfl fun _ _ ↦ by dsimp only [M]; ring)

private def stepF (tr : Nat → Nat → Nat → Int) (r1 : Nat → Nat → Int) (t : Nat) : Nat → Int :=
  fun k ↦ ∑ s ∈ Finset.range 216, mulF (r1 s) (tr s t) k

private lemma boundedF_stepF {dq1 dx1 dy1 dq2 dx2 dy2 : Nat}
    (hdq : dq1 + dq2 ≤ 36) (hdx : dx1 + dx2 ≤ 8) (hdy : dy1 + dy2 ≤ 8)
    {tr : Nat → Nat → Nat → Int} {r1 : Nat → Nat → Int} {t : Nat}
    (htr : ∀ s < 216, BoundedF dq2 dx2 dy2 (tr s t))
    (hr1 : ∀ s < 216, BoundedF dq1 dx1 dy1 (r1 s)) :
    BoundedF (dq1 + dq2) (dx1 + dx2) (dy1 + dy2) (stepF tr r1 t) := by
  intro k hk; by_contra hnot; apply hk; refine Finset.sum_eq_zero fun s hs ↦ ?_; by_contra hne
  exact hnot (boundedF_mul hdq hdx hdy
    (hr1 s (Finset.mem_range.mp hs)) (htr s (Finset.mem_range.mp hs)) k hne)

private lemma evalPolyF_stepF {R : Type*} [CommRing R] (q x y : R)
    {dq1 dx1 dy1 dq2 dx2 dy2 : Nat}
    (hdq : dq1 + dq2 ≤ 36) (hdx : dx1 + dx2 ≤ 8) (hdy : dy1 + dy2 ≤ 8)
    {tr : Nat → Nat → Nat → Int} {r1 : Nat → Nat → Int} {t : Nat}
    (htr : ∀ s < 216, BoundedF dq2 dx2 dy2 (tr s t))
    (hr1 : ∀ s < 216, BoundedF dq1 dx1 dy1 (r1 s)) :
    evalPolyF q x y (stepF tr r1 t) =
      ∑ s ∈ Finset.range 216, evalPolyF q x y (r1 s) * evalPolyF q x y (tr s t) :=
  calc evalPolyF q x y (stepF tr r1 t)
      = ∑ k ∈ Finset.range 2997, ∑ s ∈ Finset.range 216,
          (mulF (r1 s) (tr s t) k : R) * q ^ (k / 81) * x ^ ((k / 9) % 9) * y ^ (k % 9) :=
        Finset.sum_congr rfl fun _ _ ↦ by simp only [stepF, Int.cast_sum, Finset.sum_mul]
    _ = ∑ s ∈ Finset.range 216, evalPolyF q x y (mulF (r1 s) (tr s t)) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun s hs ↦
        evalPolyF_mul q x y hdq hdx hdy
          (hr1 s (Finset.mem_range.mp hs)) (htr s (Finset.mem_range.mp hs))

private def compRowF (tr1 tr2 tr3 : Nat → Row) (s t : Nat) : Nat → Int :=
  stepF (fun u v ↦ rowToF (tr3 u) v) (stepF (fun u v ↦ rowToF (tr2 u) v) (rowToF (tr1 s))) t

private def lhsF (s t : Nat) : Nat → Int := compRowF trans12 trans13 trans23 s t
private def rhsF (s t : Nat) : Nat → Int := compRowF trans23 trans13 trans12 s t

private lemma evalPolyF_compRowF (q x y : ℂ) {dx1 dy1 dx3 dy3 : Nat}
    (hdx1 : dx1 + 4 ≤ 8) (hdy1 : dy1 ≤ 8) (hdx3 : dx1 + 4 + dx3 ≤ 8) (hdy3 : dy1 + dy3 ≤ 8)
    {tr1 tr2 tr3 : Nat → Row}
    (h1 : ∀ s < 216, RowSpec 12 dx1 dy1 (tr1 s)) (h2 : ∀ s < 216, RowSpec 12 4 0 (tr2 s))
    (h3 : ∀ s < 216, RowSpec 12 dx3 dy3 (tr3 s)) {s0 : Nat} (hs0 : s0 < 216) (t0 : Nat) :
    evalPolyF q x y (compRowF tr1 tr2 tr3 s0 t0) =
      ∑ p2 : Fin 6 × Fin 6 × Fin 6, ∑ p1 : Fin 6 × Fin 6 × Fin 6,
        evalRow q x y (tr1 s0) (enc3 p1.1 p1.2.1 p1.2.2) *
          evalRow q x y (tr2 (enc3 p1.1 p1.2.1 p1.2.2)) (enc3 p2.1 p2.2.1 p2.2.2) *
          evalRow q x y (tr3 (enc3 p2.1 p2.2.1 p2.2.2)) t0 := by
  have b1 : ∀ t, BoundedF 12 dx1 dy1 (rowToF (tr1 s0) t) :=
    fun t ↦ boundedF_rowToF (by omega) (by omega) (by omega) (h1 s0 hs0) t
  have b2 : ∀ s < 216, ∀ t, BoundedF 12 4 0 (rowToF (tr2 s) t) :=
    fun s hs t ↦ boundedF_rowToF (by omega) (by omega) (by omega) (h2 s hs) t
  have b3 : ∀ s < 216, BoundedF 12 dx3 dy3 (rowToF (tr3 s) t0) :=
    fun s hs ↦ boundedF_rowToF (by omega) (by omega) (by omega) (h3 s hs) t0
  rw [compRowF, evalPolyF_stepF q x y (dq1 := 24) (dq2 := 12) (by omega) hdx3 hdy3 b3
    (fun _ _ ↦ boundedF_stepF (dq1 := 12) (dq2 := 12) (by omega) hdx1 hdy1
      (fun p hp ↦ b2 p hp _) (fun p _ ↦ b1 p))]
  simp only [evalPolyF_stepF q x y (dq1 := 12) (dq2 := 12) (by omega) hdx1 hdy1
    (fun p hp ↦ b2 p hp _) (fun p _ ↦ b1 p), sum_range_216_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p2 _ ↦ Finset.sum_congr rfl fun p1 _ ↦ ?_
  rw [evalPolyF_rowToF q x y (by omega) (by omega) (h1 s0 hs0),
    evalPolyF_rowToF q x y (by omega) (by omega) (h2 _ (by simp [enc3]; omega)),
    evalPolyF_rowToF q x y (by omega) (by omega) (h3 _ (by simp [enc3]; omega))]

private lemma evalPolyF_lhsF (q x y : ℂ) (hy : y ≠ 0) (a b c d e f : Fin 6) :
    evalPolyF q x y (lhsF (enc3 a b c) (enc3 d e f)) = (8 * y ^ 4) *
      (op12 (rMatJ q (x / y)) * op13 (rMatJ q x) * op23 (rMatJ q y)) (a, b, c) (d, e, f) := by
  rw [lhsF, evalPolyF_compRowF q x y (by omega) (by omega) (by omega) (by omega)
    (fun _ ↦ rowSpec_trans12) (fun _ ↦ rowSpec_trans13) (fun _ ↦ rowSpec_trans23)
    (by simp [enc3]; omega) (enc3 d e f)]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p2 _ ↦ Finset.sum_congr rfl fun p1 _ ↦ ?_
  rw [evalRow_trans12 q x y hy a b c p1.1 p1.2.1 p1.2.2,
    evalRow_trans13 q x y p1.1 p1.2.1 p1.2.2 p2.1 p2.2.1 p2.2.2,
    evalRow_trans23 q x y p2.1 p2.2.1 p2.2.2 d e f]; ring

private lemma evalPolyF_rhsF (q x y : ℂ) (hy : y ≠ 0) (a b c d e f : Fin 6) :
    evalPolyF q x y (rhsF (enc3 a b c) (enc3 d e f)) = (8 * y ^ 4) *
      (op23 (rMatJ q y) * op13 (rMatJ q x) * op12 (rMatJ q (x / y))) (a, b, c) (d, e, f) := by
  rw [rhsF, evalPolyF_compRowF q x y (by omega) (by omega) (by omega) (by omega)
    (fun _ ↦ rowSpec_trans23) (fun _ ↦ rowSpec_trans13) (fun _ ↦ rowSpec_trans12)
    (by simp [enc3]; omega) (enc3 d e f)]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p2 _ ↦ Finset.sum_congr rfl fun p1 _ ↦ ?_
  rw [evalRow_trans23 q x y a b c p1.1 p1.2.1 p1.2.2,
    evalRow_trans13 q x y p1.1 p1.2.1 p1.2.2 p2.1 p2.2.1 p2.2.2,
    evalRow_trans12 q x y hy p2.1 p2.2.1 p2.2.2 d e f]; ring

private def sumAbsF (f : Nat → Int) : Nat := ∑ k ∈ Finset.range 2997, (f k).natAbs

private lemma natAbs_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → Int) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma sumAbsF_add (f g : Nat → Int) :
    sumAbsF (fun k ↦ f k + g k) ≤ sumAbsF f + sumAbsF g := by
  simp only [sumAbsF, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ Int.natAbs_add_le _ _

private lemma sumAbsF_poly3ToF (p : Poly3) : sumAbsF (poly3ToF p) ≤ poly3L1 p := by
  have hxy : ∀ (dq : Nat) (pxy : PolyXY), sumAbsF (polyXYToF dq pxy) ≤ polyXYL1 pxy := by
    intro dq pxy; induction pxy with
    | nil => simp [polyXYToF, sumAbsF, polyXYL1]
    | cons hd _ ih =>
      obtain ⟨xy, c⟩ := hd
      have h1 : sumAbsF (fun k ↦ if k = dq * 81 + xy then c else 0) ≤ c.natAbs := by
        rw [sumAbsF, Finset.sum_congr rfl (fun k _ ↦ show (if k = dq * 81 + xy then c else
          0).natAbs = if k = dq * 81 + xy then c.natAbs else 0 from by split_ifs <;> simp),
          Finset.sum_ite_eq']; split_ifs <;> omega
      exact (sumAbsF_add _ _).trans (Nat.add_le_add h1 ih)
  induction p with
  | nil => simp [poly3ToF, sumAbsF, poly3L1]
  | cons hd _ ih => exact (sumAbsF_add _ _).trans (Nat.add_le_add (hxy hd.1 hd.2) ih)

private lemma sum_range_sumAbsF_rowToF (r : Row) :
    (∑ t ∈ Finset.range 216, sumAbsF (rowToF r t)) ≤ rowL1 r := by
  induction r with
  | nil => simp [rowToF, sumAbsF, rowL1]
  | cons hd tl ih =>
    obtain ⟨s, p⟩ := hd
    have h1 : (∑ t ∈ Finset.range 216, sumAbsF (fun k ↦ if s = t then poly3ToF p k else 0)) ≤
        poly3L1 p := by
      rw [Finset.sum_congr rfl (fun t _ ↦ show sumAbsF (fun k ↦ if s = t then poly3ToF p k else 0)
          = if t = s then sumAbsF (poly3ToF p) else 0 from by
        by_cases h : s = t <;> simp [h, eq_comm, sumAbsF]), Finset.sum_ite_eq']
      split_ifs <;> [exact sumAbsF_poly3ToF p; exact Nat.zero_le _]
    calc _ ≤ ∑ t ∈ Finset.range 216,
          (sumAbsF (fun k ↦ if s = t then poly3ToF p k else 0) + sumAbsF (rowToF tl t)) :=
          Finset.sum_le_sum fun _ _ ↦ sumAbsF_add _ _
      _ ≤ poly3L1 p + rowL1 tl := by rw [Finset.sum_add_distrib]; exact Nat.add_le_add h1 ih

private lemma sumAbsF_mul {dq1 dx1 dy1 dq2 dx2 dy2 : Nat}
    (hdq : dq1 + dq2 ≤ 36) (hdx : dx1 + dx2 ≤ 8) (hdy : dy1 + dy2 ≤ 8)
    {f g : Nat → Int} (hf : BoundedF dq1 dx1 dy1 f) (hg : BoundedF dq2 dx2 dy2 g) :
    sumAbsF (mulF f g) ≤ sumAbsF f * sumAbsF g := by
  calc sumAbsF (mulF f g)
      ≤ ∑ k ∈ Finset.range 2997, ∑ j ∈ Finset.range (k + 1), (f j).natAbs * (g (k - j)).natAbs :=
        Finset.sum_le_sum fun _ _ ↦ (natAbs_finset_sum_le _ _).trans_eq
          (Finset.sum_congr rfl fun _ _ ↦ Int.natAbs_mul _ _)
    _ = ∑ j ∈ Finset.range 2997, ∑ m ∈ Finset.range 2997, (f j).natAbs * (g m).natAbs :=
        sum_range_cauchy 2997 (fun j m ↦ (f j).natAbs * (g m).natAbs) fun j m _ ↦ by
          by_cases hfj : f j = 0; · simp [hfj]
          by_cases hgm : g m = 0; · simp [hgm]
          exfalso; obtain ⟨_, _, _, _⟩ := hf j hfj; obtain ⟨_, _, _, _⟩ := hg m hgm; omega
    _ = sumAbsF f * sumAbsF g := (Finset.sum_mul_sum _ _ _ _).symm

private lemma sumAbsF_stepF {dq1 dx1 dy1 dq2 dx2 dy2 : Nat}
    (hdq : dq1 + dq2 ≤ 36) (hdx : dx1 + dx2 ≤ 8) (hdy : dy1 + dy2 ≤ 8)
    {tr : Nat → Nat → Nat → Int} {r1 : Nat → Nat → Int} {t : Nat}
    (htr : ∀ s < 216, BoundedF dq2 dx2 dy2 (tr s t))
    (hr1 : ∀ s < 216, BoundedF dq1 dx1 dy1 (r1 s)) :
    sumAbsF (stepF tr r1 t) ≤ ∑ s ∈ Finset.range 216, sumAbsF (r1 s) * sumAbsF (tr s t) :=
  calc sumAbsF (stepF tr r1 t)
      ≤ ∑ k ∈ Finset.range 2997, ∑ s ∈ Finset.range 216, (mulF (r1 s) (tr s t) k).natAbs :=
        Finset.sum_le_sum fun _ _ ↦ natAbs_finset_sum_le _ _
    _ = ∑ s ∈ Finset.range 216, sumAbsF (mulF (r1 s) (tr s t)) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun s hs ↦
        sumAbsF_mul hdq hdx hdy (hr1 s (Finset.mem_range.mp hs)) (htr s (Finset.mem_range.mp hs))

private lemma sumAbsF_compRowF {dx1 dy1 dx3 dy3 : Nat}
    (hdx1 : dx1 + 4 ≤ 8) (hdy1 : dy1 ≤ 8) (hdx3 : dx1 + 4 + dx3 ≤ 8) (hdy3 : dy1 + dy3 ≤ 8)
    {tr1 tr2 tr3 : Nat → Row}
    (h1 : ∀ s < 216, RowSpec 12 dx1 dy1 (tr1 s)) (h2 : ∀ s < 216, RowSpec 12 4 0 (tr2 s))
    (h3 : ∀ s < 216, RowSpec 12 dx3 dy3 (tr3 s))
    (hl1 : ∀ s < 216, rowL1 (tr1 s) ≤ 72) (hl2 : ∀ s < 216, rowL1 (tr2 s) ≤ 72)
    (hl3 : ∀ s < 216, rowL1 (tr3 s) ≤ 72) {s0 t0 : Nat} (hs0 : s0 < 216) (ht0 : t0 < 216) :
    sumAbsF (compRowF tr1 tr2 tr3 s0 t0) ≤ 72 ^ 3 := by
  have b1 : ∀ p, BoundedF 12 dx1 dy1 (rowToF (tr1 s0) p) :=
    fun p ↦ boundedF_rowToF (by omega) (by omega) (by omega) (h1 s0 hs0) p
  have b2 : ∀ u < 216, ∀ p, BoundedF 12 4 0 (rowToF (tr2 u) p) :=
    fun u hu p ↦ boundedF_rowToF (by omega) (by omega) (by omega) (h2 u hu) p
  have b3 : ∀ u < 216, BoundedF 12 dx3 dy3 (rowToF (tr3 u) t0) :=
    fun u hu ↦ boundedF_rowToF (by omega) (by omega) (by omega) (h3 u hu) t0
  let mid := stepF (fun a b ↦ rowToF (tr2 a) b) (rowToF (tr1 s0))
  have hmid : (∑ u ∈ Finset.range 216, sumAbsF (mid u)) ≤ 72 * 72 := calc
    _ ≤ ∑ u ∈ Finset.range 216, ∑ p ∈ Finset.range 216,
          sumAbsF (rowToF (tr1 s0) p) * sumAbsF (rowToF (tr2 p) u) :=
        Finset.sum_le_sum fun u _ ↦ sumAbsF_stepF (dq1 := 12) (dq2 := 12) (by omega) hdx1 hdy1
          (fun p hp ↦ b2 p hp u) (fun p _ ↦ b1 p)
    _ = ∑ p ∈ Finset.range 216,
          sumAbsF (rowToF (tr1 s0) p) * ∑ u ∈ Finset.range 216, sumAbsF (rowToF (tr2 p) u) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ Finset.range 216, sumAbsF (rowToF (tr1 s0) p) * 72 :=
        Finset.sum_le_sum fun p hp ↦ Nat.mul_le_mul_left _
          ((sum_range_sumAbsF_rowToF (tr2 p)).trans (hl2 p (Finset.mem_range.mp hp)))
    _ ≤ 72 * 72 := by
        rw [← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ ((sum_range_sumAbsF_rowToF (tr1 s0)).trans (hl1 s0 hs0))
  calc sumAbsF (compRowF tr1 tr2 tr3 s0 t0)
      ≤ ∑ u ∈ Finset.range 216, sumAbsF (mid u) * sumAbsF (rowToF (tr3 u) t0) :=
        sumAbsF_stepF (dq1 := 24) (dq2 := 12) (by omega) hdx3 hdy3 b3 fun u _ ↦
          boundedF_stepF (dq1 := 12) (dq2 := 12) (by omega) hdx1 hdy1
            (fun p hp ↦ b2 p hp u) (fun p _ ↦ b1 p)
    _ ≤ ∑ u ∈ Finset.range 216, sumAbsF (mid u) * 72 :=
        Finset.sum_le_sum fun u hu ↦ Nat.mul_le_mul_left _
          ((Finset.single_le_sum (f := fun t ↦ sumAbsF (rowToF (tr3 u) t))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr ht0)).trans
            ((sum_range_sumAbsF_rowToF (tr3 u)).trans (hl3 u (Finset.mem_range.mp hu))))
    _ ≤ 72 * 72 * 72 := by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ hmid

private lemma eq_zero_of_sum_pow_eq_zero {B : Nat} (hB : 0 < B) :
    ∀ (n : Nat) (d : Nat → Int), (∑ k ∈ Finset.range n, d k * (B : Int) ^ k) = 0 →
      (∀ k < n, (d k).natAbs < B) → ∀ k < n, d k = 0
  | 0, _, _, _, _, hk => by omega
  | n + 1, d, hsum, hlt, k, hk => by
    rw [Finset.sum_range_succ', pow_zero, mul_one, show (∑ i ∈ Finset.range n,
        d (i + 1) * (B : Int) ^ (i + 1)) = (B : Int) * ∑ i ∈ Finset.range n,
        d (i + 1) * (B : Int) ^ i from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring] at hsum
    have hd0 : d 0 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd_left.mp
      ⟨-(∑ i ∈ Finset.range n, d (i + 1) * (B : Int) ^ i), by linarith⟩) (hlt 0 (by omega)))
    rw [hd0, add_zero] at hsum
    have ih := eq_zero_of_sum_pow_eq_zero hB n (fun i ↦ d (i + 1))
      ((mul_eq_zero.mp hsum).resolve_left (by omega)) (fun i hi ↦ hlt (i + 1) (by omega))
    rcases k with _ | k
    · exact hd0
    · exact ih k (by omega)

/-! ### Kronecker `(pos, neg) : Nat × Nat` verification -/

private def baseB : Nat := 1048576
private def baseB9 : Nat := baseB ^ 9
private def baseB81 : Nat := baseB ^ 81
private def evalPN (pn : Nat × Nat) : Int := (pn.1 : Int) - (pn.2 : Int)

private def combPN (a b : Nat × Nat) : Option (Nat × Nat) :=
  let p := a.1 + b.1; let n := a.2 + b.2
  if Nat.beq p n then none else some (p, n)

private def mulPN (a b : Nat × Nat) : Nat × Nat :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def eqPN (a b : Nat × Nat) : Bool := Nat.beq (a.1 + b.2) (b.1 + a.2)
private abbrev RowPN := List (Nat × (Nat × Nat))

private def evalRowPN (r : RowPN) (t : Nat) : Int :=
  evalList (fun s pn ↦ if s = t then evalPN pn else 0) r

private lemma evalRowPN_cons (s : Nat) (pn : Nat × Nat) (r : RowPN) (t : Nat) :
    evalRowPN ((s, pn) :: r) t = (if s = t then evalPN pn else 0) + evalRowPN r t := rfl

private lemma combPN_eval_row (t _s : Nat) (v1 v2 : Nat × Nat) :
    (combPN v1 v2 = none →
      (if _s = t then evalPN v1 else 0) + (if _s = t then evalPN v2 else 0) = 0) ∧
    (∀ v, combPN v1 v2 = some v →
      (if _s = t then evalPN v else 0) =
        (if _s = t then evalPN v1 else 0) + (if _s = t then evalPN v2 else 0)) := by
  rw [combPN]; by_cases h : Nat.beq (v1.1 + v2.1) (v1.2 + v2.2)
  · have heq := Nat.eq_of_beq_eq_true h
    simp only [h, ↓reduceIte]; refine ⟨fun _ ↦ ?_, fun _ hs ↦ (by cases hs)⟩
    by_cases hst : _s = t <;> simp [hst, evalPN]; omega
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hn ↦ (by cases hn), fun v hs ↦ ?_⟩
    cases hs; by_cases hst : _s = t <;> simp [hst, evalPN]; omega

private lemma evalPN_mulPN (a b : Nat × Nat) : evalPN (mulPN a b) = evalPN a * evalPN b := by
  simp only [evalPN, mulPN]; push_cast; ring

private def addRowPN (r1 r2 : RowPN) : RowPN := mergeSorted combPN r1 r2
private def scaleRowPN (v1 : Nat × Nat) (r2 : RowPN) : RowPN :=
  r2.map fun sp ↦ (sp.1, mulPN v1 sp.2)
private def stepRowPN (tr : Nat → RowPN) (r1 : RowPN) : RowPN :=
  r1.foldl (fun acc sp ↦ addRowPN acc (scaleRowPN sp.2 (tr sp.1))) []

private def eqRowPN : RowPN → RowPN → Bool
  | [], [] => true
  | (k1, v1) :: t1, (k2, v2) :: t2 => Nat.beq k1 k2 && eqPN v1 v2 && eqRowPN t1 t2
  | _, _ => false

private lemma evalRowPN_scaleRowPN (v1 : Nat × Nat) (r2 : RowPN) (t : Nat) :
    evalRowPN (scaleRowPN v1 r2) t = evalPN v1 * evalRowPN r2 t := by
  induction r2 with
  | nil => simp [scaleRowPN, evalRowPN, evalList]
  | cons _ _ ih =>
    rw [scaleRowPN, List.map_cons, evalRowPN_cons, evalRowPN_cons, evalPN_mulPN]
    change _ + evalRowPN (scaleRowPN v1 _) t = _; rw [ih]; split_ifs <;> ring

private def RowBoundedPN (r : RowPN) : Prop := ∀ sp ∈ r, sp.1 < 216

private lemma evalRowPN_eq_sum_range {r : RowPN} (hr : RowBoundedPN r) (g : Nat → Int) :
    (∑ s ∈ Finset.range 216, evalRowPN r s * g s) =
      (r.map fun sp ↦ evalPN sp.2 * g sp.1).sum := by
  induction r with
  | nil => simp [evalRowPN, evalList]
  | cons hd tl ih =>
    obtain ⟨s1, pn1⟩ := hd; have hs1 : s1 < 216 := hr (s1, pn1) (by simp)
    simp only [List.map_cons, List.sum_cons]; rw [← ih fun sp h ↦ hr sp (by simp [h])]
    have hsum : (∑ s ∈ Finset.range 216, evalRowPN ((s1, pn1) :: tl) s * g s) =
        (∑ s ∈ Finset.range 216, (if s = s1 then evalPN pn1 * g s else 0)) +
          ∑ s ∈ Finset.range 216, evalRowPN tl s * g s := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [evalRowPN_cons]; by_cases h : s1 = s <;> simp [h, Ne.symm, add_mul]
    rw [hsum, Finset.sum_ite_eq']; simp [hs1]

private lemma stepRowPN_spec {tr : Nat → RowPN} (htr : ∀ s < 216, RowBoundedPN (tr s))
    {r1 : RowPN} (hr1 : RowBoundedPN r1) (t : Nat) :
    RowBoundedPN (stepRowPN tr r1) ∧
    evalRowPN (stepRowPN tr r1) t =
      ∑ s ∈ Finset.range 216, evalRowPN r1 s * evalRowPN (tr s) t := by
  have hs := foldl_mergeSorted (fun s pn ↦ if s = t then evalPN pn else 0)
    (fun s _ ↦ s < 216) (fun s _ ↦ s < 216) combPN (combPN_eval_row t) (fun _ _ _ h1 _ _ _ ↦ h1)
    (fun s1 pn1 ↦ scaleRowPN pn1 (tr s1)) (fun s1 pn1 ↦ evalPN pn1 * evalRowPN (tr s1) t)
    (fun s1 _ hs1 sp hsp ↦ by
      rcases List.mem_map.mp hsp with ⟨⟨s2, pn2⟩, hmem, rfl⟩; exact htr s1 hs1 (s2, pn2) hmem)
    (fun s1 pn1 _ ↦ evalRowPN_scaleRowPN pn1 (tr s1) t) r1 hr1 [] (fun _ h ↦ by cases h)
  refine ⟨hs.1, ?_⟩
  rw [stepRowPN]; simp only [addRowPN] at hs ⊢
  rw [evalRowPN, hs.2, show evalList (fun s pn ↦ if s = t then evalPN pn else 0) [] = 0 from rfl,
    zero_add, ← evalRowPN_eq_sum_range hr1 (fun s ↦ evalRowPN (tr s) t)]

private lemma eqRowPN_eq : ∀ r1 r2 : RowPN, eqRowPN r1 r2 = true →
    ∀ t, evalRowPN r1 t = evalRowPN r2 t
  | [], [], _, _ => rfl
  | (k1, v1) :: t1, (k2, v2) :: t2, h, t => by
    simp only [eqRowPN, Bool.and_eq_true, eqPN] at h
    have hk : k1 = k2 := Nat.eq_of_beq_eq_true h.1.1
    have hv : evalPN v1 = evalPN v2 := by
      have := Nat.eq_of_beq_eq_true h.1.2; simp only [evalPN]; omega
    rw [evalRowPN_cons, evalRowPN_cons, hk, hv, eqRowPN_eq t1 t2 h.2 t]
  | [], _ :: _, h, _ => by simp [eqRowPN] at h
  | _ :: _, [], h, _ => by simp [eqRowPN] at h

private def packXYStep (qm : Nat) (a : Nat × Nat) (xyc : Nat × Int) : Nat × Nat :=
  let m := qm * baseB9 ^ (xyc.1 / 9) * baseB ^ (xyc.1 % 9)
  match xyc.2 with | Int.ofNat n => (a.1 + n * m, a.2) | Int.negSucc n => (a.1, a.2 + (n + 1) * m)

private def packPoly3 (p : Poly3) : Nat × Nat :=
  p.foldl (fun acc qp ↦ qp.2.foldl (packXYStep (baseB81 ^ qp.1)) acc) (0, 0)

private lemma evalPN_packPoly3 (p : Poly3) :
    evalPN (packPoly3 p) = evalPoly3 (baseB81 : Int) (baseB9 : Int) (baseB : Int) p := by
  have hxy : ∀ (dq : Nat) (pxy : PolyXY) (acc : Nat × Nat),
      evalPN (pxy.foldl (packXYStep (baseB81 ^ dq)) acc) =
        evalPN acc + (baseB81 : Int) ^ dq * evalPolyXY (baseB9 : Int) (baseB : Int) pxy := by
    intro dq pxy; induction pxy with
    | nil => intro acc; simp [evalPolyXY, evalList]
    | cons hd _ ih =>
      intro acc; obtain ⟨xy, c⟩ := hd; simp only [List.foldl_cons, evalPolyXY_cons, Int.cast_id]
      rw [ih]; cases c with
      | ofNat n => simp only [packXYStep, evalPN, Int.ofNat_eq_natCast]; push_cast; ring
      | negSucc n =>
        simp only [packXYStep, evalPN,
          show (Int.negSucc n : Int) = -((n : Int) + 1) from by omega]
        push_cast; ring
  suffices h : ∀ acc,
      evalPN (p.foldl (fun a qp ↦ qp.2.foldl (packXYStep (baseB81 ^ qp.1)) a) acc) =
        evalPN acc + evalPoly3 (baseB81 : Int) (baseB9 : Int) (baseB : Int) p by
    simpa [packPoly3, evalPN] using h (0, 0)
  induction p with
  | nil => intro acc; simp [evalPoly3, evalList]
  | cons _ _ ih => intro acc; simp only [List.foldl_cons]; rw [ih, hxy, evalPoly3_cons]; ring

private def mapRowPN (r : Row) : RowPN := r.map fun sp ↦ (sp.1, packPoly3 sp.2)

private lemma evalRowPN_mapRowPN (r : Row) (t : Nat) :
    evalRowPN (mapRowPN r) t = evalRow (baseB81 : Int) (baseB9 : Int) (baseB : Int) r t := by
  induction r with
  | nil => rfl
  | cons _ tl ih =>
    rw [mapRowPN, List.map_cons, evalRowPN_cons, evalRow_cons]
    change _ + evalRowPN (mapRowPN tl) t = _; rw [ih, evalPN_packPoly3]

private def trans12PN (s : Nat) : RowPN := mapRowPN (trans12 s)
private def trans13PN (s : Nat) : RowPN := mapRowPN (trans13 s)
private def trans23PN (s : Nat) : RowPN := mapRowPN (trans23 s)
private def lhsPN (s : Nat) : RowPN := stepRowPN trans23PN (stepRowPN trans13PN (trans12PN s))
private def rhsPN (s : Nat) : RowPN := stepRowPN trans12PN (stepRowPN trans13PN (trans23PN s))

private lemma rowBoundedPN_map {dqMax dxMax dyMax : Nat} {r : Row}
    (hr : RowSpec dqMax dxMax dyMax r) : RowBoundedPN (mapRowPN r) := by
  rintro sp hsp; rcases List.mem_map.mp hsp with ⟨⟨s, p⟩, hmem, rfl⟩; exact (hr (s, p) hmem).1

private lemma evalRowPN_compRowPN {dx1 dy1 dx3 dy3 : Nat}
    (hdx1 : dx1 + 4 ≤ 8) (hdy1 : dy1 ≤ 8) (hdx3 : dx1 + 4 + dx3 ≤ 8) (hdy3 : dy1 + dy3 ≤ 8)
    {tr1 tr2 tr3 : Nat → Row}
    (h1 : ∀ s < 216, RowSpec 12 dx1 dy1 (tr1 s)) (h2 : ∀ s < 216, RowSpec 12 4 0 (tr2 s))
    (h3 : ∀ s < 216, RowSpec 12 dx3 dy3 (tr3 s)) {s : Nat} (hs : s < 216) (t : Nat) :
    evalRowPN (stepRowPN (fun u ↦ mapRowPN (tr3 u))
        (stepRowPN (fun u ↦ mapRowPN (tr2 u)) (mapRowPN (tr1 s)))) t =
      evalPolyF (baseB81 : Int) (baseB9 : Int) (baseB : Int) (compRowF tr1 tr2 tr3 s t) := by
  have hst1 := stepRowPN_spec (fun u hu ↦ rowBoundedPN_map (h2 u hu)) (rowBoundedPN_map (h1 s hs))
  have hst2 := stepRowPN_spec (fun u hu ↦ rowBoundedPN_map (h3 u hu)) (hst1 0).1 t
  have bf1 : ∀ p, BoundedF 12 dx1 dy1 (rowToF (tr1 s) p) :=
    fun p ↦ boundedF_rowToF (by omega) (by omega) (by omega) (h1 s hs) p
  have bf2 : ∀ u < 216, ∀ p, BoundedF 12 4 0 (rowToF (tr2 u) p) :=
    fun u hu p ↦ boundedF_rowToF (by omega) (by omega) (by omega) (h2 u hu) p
  have bf3 : ∀ u < 216, BoundedF 12 dx3 dy3 (rowToF (tr3 u) t) :=
    fun u hu ↦ boundedF_rowToF (by omega) (by omega) (by omega) (h3 u hu) t
  rw [hst2.2, compRowF, evalPolyF_stepF (baseB81 : Int) (baseB9 : Int) (baseB : Int)
    (dq1 := 24) (dq2 := 12) (by omega) hdx3 hdy3 bf3 (fun _ _ ↦ boundedF_stepF (dq1 := 12)
      (dq2 := 12) (by omega) hdx1 hdy1 (fun p hp ↦ bf2 p hp _) (fun p _ ↦ bf1 p))]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [(hst1 u).2, evalPolyF_stepF (baseB81 : Int) (baseB9 : Int) (baseB : Int) (dq1 := 12)
      (dq2 := 12) (by omega) hdx1 hdy1 (fun p hp ↦ bf2 p hp u) (fun p _ ↦ bf1 p),
    evalRowPN_mapRowPN, ← evalPolyF_rowToF (baseB81 : Int) (baseB9 : Int) (baseB : Int)
      (by omega) (by omega) (h3 u (Finset.mem_range.mp hu)) t]
  refine congrArg (· * evalPolyF _ _ _ (rowToF (tr3 u) t)) (Finset.sum_congr rfl fun p hp ↦ ?_)
  rw [evalRowPN_mapRowPN, evalRowPN_mapRowPN,
    ← evalPolyF_rowToF (baseB81 : Int) (baseB9 : Int) (baseB : Int) (by omega) (by omega)
      (h1 s hs) p,
    ← evalPolyF_rowToF (baseB81 : Int) (baseB9 : Int) (baseB : Int) (by omega) (by omega)
      (h2 p (Finset.mem_range.mp hp)) u]

private def ybeSlice (a off : Nat) : Bool :=
  (List.range 18).all fun i ↦ eqRowPN (lhsPN (a * 36 + off + i)) (rhsPN (a * 36 + off + i))

private lemma ybe_0a : ybeSlice 0 0 = true := by decide
private lemma ybe_0b : ybeSlice 0 18 = true := by decide
private lemma ybe_1a : ybeSlice 1 0 = true := by decide
private lemma ybe_1b : ybeSlice 1 18 = true := by decide
private lemma ybe_2a : ybeSlice 2 0 = true := by decide
private lemma ybe_2b : ybeSlice 2 18 = true := by decide
private lemma ybe_3a : ybeSlice 3 0 = true := by decide
private lemma ybe_3b : ybeSlice 3 18 = true := by decide
private lemma ybe_4a : ybeSlice 4 0 = true := by decide
private lemma ybe_4b : ybeSlice 4 18 = true := by decide
private lemma ybe_5a : ybeSlice 5 0 = true := by decide
private lemma ybe_5b : ybeSlice 5 18 = true := by decide

private lemma ybeSlice_all : ∀ a : Fin 6, ybeSlice a.val 0 = true ∧ ybeSlice a.val 18 = true
  | ⟨0, _⟩ => ⟨ybe_0a, ybe_0b⟩ | ⟨1, _⟩ => ⟨ybe_1a, ybe_1b⟩ | ⟨2, _⟩ => ⟨ybe_2a, ybe_2b⟩
  | ⟨3, _⟩ => ⟨ybe_3a, ybe_3b⟩ | ⟨4, _⟩ => ⟨ybe_4a, ybe_4b⟩ | ⟨5, _⟩ => ⟨ybe_5a, ybe_5b⟩

private lemma lhsPN_eq_rhsPN {s : Nat} (hs : s < 216) (t : Nat) :
    evalRowPN (lhsPN s) t = evalRowPN (rhsPN s) t := by
  have hmem : ∀ a off i, ybeSlice a off = true → i < 18 →
      evalRowPN (lhsPN (a * 36 + off + i)) t = evalRowPN (rhsPN (a * 36 + off + i)) t := by
    intro a off i hsl hi; simp only [ybeSlice, List.all_eq_true, List.mem_range] at hsl
    exact eqRowPN_eq _ _ (hsl i hi) t
  by_cases hbc : s % 36 < 18
  · rw [show s = (s / 36) * 36 + 0 + s % 36 from by omega]
    exact hmem _ 0 _ (ybeSlice_all ⟨s / 36, by omega⟩).1 hbc
  · rw [show s = (s / 36) * 36 + 18 + (s % 36 - 18) from by omega]
    exact hmem _ 18 _ (ybeSlice_all ⟨s / 36, by omega⟩).2 (by omega)

private lemma evalPolyF_baseB (f : Nat → Int) :
    evalPolyF (baseB81 : Int) (baseB9 : Int) (baseB : Int) f =
      ∑ k ∈ Finset.range 2997, f k * (baseB : Int) ^ k := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Int.cast_id, show (baseB81 : Int) = (baseB : Int) ^ 81 from by simp [baseB81],
    show (baseB9 : Int) = (baseB : Int) ^ 9 from by simp [baseB9], ← pow_mul]
  rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, show 81 * (k / 81) + (9 * ((k / 9) % 9) + k % 9)
    = k from by omega]

private lemma lhsF_eq_rhsF {s t : Nat} (hs : s < 216) (ht : t < 216) :
    ∀ k < 2997, lhsF s t k = rhsF s t k := by
  let d : Nat → Int := fun k ↦ lhsF s t k - rhsF s t k
  have heval : evalPolyF (baseB81 : Int) (baseB9 : Int) (baseB : Int) (lhsF s t) =
      evalPolyF (baseB81 : Int) (baseB9 : Int) (baseB : Int) (rhsF s t) := by
    rw [lhsF, rhsF, ← evalRowPN_compRowPN (by omega) (by omega) (by omega) (by omega)
        (fun _ ↦ rowSpec_trans12) (fun _ ↦ rowSpec_trans13) (fun _ ↦ rowSpec_trans23) hs t,
      ← evalRowPN_compRowPN (by omega) (by omega) (by omega) (by omega)
        (fun _ ↦ rowSpec_trans23) (fun _ ↦ rowSpec_trans13) (fun _ ↦ rowSpec_trans12) hs t]
    exact lhsPN_eq_rhsPN hs t
  have hsum : (∑ k ∈ Finset.range 2997, d k * (baseB : Int) ^ k) = 0 := by
    rw [evalPolyF_baseB, evalPolyF_baseB] at heval
    have hsub := sub_eq_zero.mpr heval; rw [← Finset.sum_sub_distrib] at hsub
    exact Eq.trans (Finset.sum_congr rfl fun k _ ↦ by dsimp only [d]; ring) hsub
  have hsl : sumAbsF (lhsF s t) ≤ 72 ^ 3 := sumAbsF_compRowF (by omega) (by omega) (by omega)
    (by omega) (fun _ ↦ rowSpec_trans12) (fun _ ↦ rowSpec_trans13) (fun _ ↦ rowSpec_trans23)
    (fun _ ↦ rowL1_trans12) (fun _ ↦ rowL1_trans13) (fun _ _ ↦ rowL1_trans23 _) hs ht
  have hsr : sumAbsF (rhsF s t) ≤ 72 ^ 3 := sumAbsF_compRowF (by omega) (by omega) (by omega)
    (by omega) (fun _ ↦ rowSpec_trans23) (fun _ ↦ rowSpec_trans13) (fun _ ↦ rowSpec_trans12)
    (fun _ _ ↦ rowL1_trans23 _) (fun _ ↦ rowL1_trans13) (fun _ ↦ rowL1_trans12) hs ht
  have hbound : ∀ k < 2997, (d k).natAbs < baseB := fun k hk ↦ by
    have h1 := (Finset.single_le_sum (f := fun j ↦ (lhsF s t j).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hk)).trans hsl
    have h2 := (Finset.single_le_sum (f := fun j ↦ (rhsF s t j).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hk)).trans hsr
    have hsub : (d k).natAbs ≤ (lhsF s t k).natAbs + (rhsF s t k).natAbs := by
      dsimp only [d]; rw [sub_eq_add_neg]
      exact (Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_neg])
    have hbase : baseB = 1048576 := rfl; omega
  intro k hk
  have hz := eq_zero_of_sum_pow_eq_zero (by norm_num [baseB] : 0 < baseB) 2997 d hsum hbound k hk
  dsimp only [d] at hz; omega

/-! ### Yang–Baxter equation -/

/-- Yang–Baxter equation for the polynomial core `rMatJ` (for `y ≠ 0`). -/
theorem rMatJ_ybe (q x y : ℂ) (hy : y ≠ 0) :
    op12 (rMatJ q (x / y)) * op13 (rMatJ q x) * op23 (rMatJ q y) =
      op23 (rMatJ q y) * op13 (rMatJ q x) * op12 (rMatJ q (x / y)) := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (8 : ℂ) ≠ 0) (pow_ne_zero 4 hy))
  rw [← evalPolyF_lhsF q x y hy a b c d e f, ← evalPolyF_rhsF q x y hy a b c d e f]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [lhsF_eq_rhsF (by simp [enc3]; omega) (by simp [enc3]; omega) k (Finset.mem_range.mp hk)]

/-- Yang–Baxter equation for the normalized $D^{(2)}_3$ R-matrix `rMat`
(`Paper.tex`, Eq. `\eqref{YBE}`). -/
theorem rMat_ybe (γ u v : ℂ) :
    op12 (rMat γ (u - v)) * op13 (rMat γ u) * op23 (rMat γ v) =
      op23 (rMat γ v) * op13 (rMat γ u) * op12 (rMat γ (u - v)) := by
  have hr1 : rMat γ (u - v) = Complex.exp (-2 * (u - v) - 6 * Complex.I * γ) •
      rMatJ (Complex.exp (Complex.I * γ)) (Complex.exp u / Complex.exp v) := by
    rw [rMat_def]; congr 2; exact Complex.exp_sub u v
  have hybe := rMatJ_ybe (Complex.exp (Complex.I * γ)) (Complex.exp u) (Complex.exp v)
    (Complex.exp_ne_zero v)
  rw [hr1, rMat_def γ u, rMat_def γ v, op12_smul, op13_smul, op23_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; rw [hybe]; congr 1; ring

end Papers.arxiv_2307_11511
