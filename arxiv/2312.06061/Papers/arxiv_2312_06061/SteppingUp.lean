module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riley Britten, Michael Kinyon, Kenneth Kunen,
   and J. D. Phillips, "Loops with universal and semi-universal flexibility", arXiv:2312.06061 (v1),
   https://arxiv.org/abs/2312.06061. Original paper copyright (c) 2023 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2312_06061.UFIPMoufang

/-!
# Associating Products, Strongly Associating Sets, and Stepping-Up Loops (Section 6)

Formalization of Section 6 (`\label{sec:diassoc}`, lines 603--743; `\label{def:step}`) from
*Loops with universal and semi-universal flexibility* (`arXiv:2312.06061v1`), covering
Definition 6.1 (`IsAssocProd`, `Associates`, `leftAssocProd`), Definition 6.2 & Lemma 6.3
(`HasBoundedDiassoc`), Definition 6.4 (`SetStronglyAssociates`, `StronglyAssociates`,
`SignedTripleAssociates`), and Definition 6.5 & Lemma 6.6 (`IsSteppingUp`,
`IsMoufang.isSteppingUp`, `IsSteppingUp.isDiassociative`). Source discrepancies: None in Section 6.
-/
@[expose] public section
namespace Papers.arxiv_2312_06061
open Loop
/-! ### Definition 6.1: Associating Tuples `A(x_1, ..., x_n)` -/
/-- `IsAssocProd xs u` holds when `u` is the value of some binary parenthesization of `xs`. -/
inductive IsAssocProd {L : Type*} [Loop L] : List L → L → Prop
  | single (x : L) : IsAssocProd [x] x
  | mul {xs ys : List L} {u v : L} :
      xs ≠ [] → ys ≠ [] → IsAssocProd xs u → IsAssocProd ys v → IsAssocProd (xs ++ ys) (u * v)
/-- A list `xs` in `L` *associates* (`A(x_1, ..., x_n)`) if all parenthesized products agree. -/
def Associates {L : Type*} [Loop L] (xs : List L) : Prop :=
  ∀ u v : L, IsAssocProd xs u → IsAssocProd xs v → u = v
/-- Canonical left-associated product of a list in `L`. -/
def leftAssocProd {L : Type*} [Loop L] : List L → L
  | [] => 1
  | x :: xs => xs.foldl (· * ·) x
section Main
variable {L : Type*} [Loop L]
@[simp, grind =] theorem leftAssocProd_nil : leftAssocProd ([] : List L) = 1 := rfl
@[simp, grind =] theorem leftAssocProd_singleton (x : L) : leftAssocProd [x] = x := rfl
@[simp, grind =] theorem leftAssocProd_cons_cons (x y : L) (zs : List L) :
    leftAssocProd (x :: y :: zs) = leftAssocProd ((x * y) :: zs) := rfl
private theorem leftAssocProd_append_singleton {xs : List L} (hxs : xs ≠ []) (y : L) :
    leftAssocProd (xs ++ [y]) = leftAssocProd xs * y := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons _ _ => simp [leftAssocProd, List.foldl_append]
private theorem isAssocProd_ne_nil {xs : List L} {u : L} (h : IsAssocProd xs u) : xs ≠ [] := by
  cases h with
  | single _ => exact List.cons_ne_nil _ _
  | mul h _ _ _ => exact List.append_ne_nil_of_left_ne_nil h _
/-- The canonical left-associated product of any nonempty list is an associated product. -/
theorem leftAssocProd_isAssocProd {xs : List L} (hxs : xs ≠ []) :
    IsAssocProd xs (leftAssocProd xs) := by
  induction xs using List.reverseRecOn with
  | nil => exact absurd rfl hxs
  | append_singleton ys y ih =>
    by_cases hys : ys = []; · subst hys; exact .single y
    · rw [leftAssocProd_append_singleton hys y]
      exact .mul hys (List.cons_ne_nil y []) (ih hys) (.single y)
/-- If `xs` associates, any associated product of `xs` equals `leftAssocProd xs`. -/
theorem Associates.eq_leftAssocProd {xs : List L} (h : Associates xs) {u : L}
    (hu : IsAssocProd xs u) : u = leftAssocProd xs :=
  h u (leftAssocProd xs) hu (leftAssocProd_isAssocProd (isAssocProd_ne_nil hu))
/-- If `xs ++ ys` associates and `xs, ys` are nonempty, then
`leftAssocProd xs * leftAssocProd ys = leftAssocProd (xs ++ ys)`. -/
theorem Associates.mul_eq {xs ys : List L} (h : Associates (xs ++ ys))
    (hxs : xs ≠ []) (hys : ys ≠ []) :
    leftAssocProd xs * leftAssocProd ys = leftAssocProd (xs ++ ys) :=
  h.eq_leftAssocProd (.mul hxs hys (leftAssocProd_isAssocProd hxs) (leftAssocProd_isAssocProd hys))
private theorem isAssocProd_singleton_iff {x u : L} : IsAssocProd [x] u ↔ u = x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .single x⟩; generalize hzs : [x] = zs at h; cases h with
  | single _ => exact (List.singleton_inj.mp hzs).symm
  | mul hxs hys _ _ =>
    have hl := congrArg List.length hzs; simp only [List.length_singleton, List.length_append] at hl
    have := List.length_pos_iff.mpr hxs; have := List.length_pos_iff.mpr hys; omega
private theorem isAssocProd_split_iff {zs : List L} (hlen : 2 ≤ zs.length) {u : L} :
    IsAssocProd zs u ↔ ∃ i : ℕ, 1 ≤ i ∧ i < zs.length ∧
      ∃ a b : L, IsAssocProd (zs.take i) a ∧ IsAssocProd (zs.drop i) b ∧ u = a * b := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · generalize hzs' : zs = zs' at h; cases h with
    | single _ => simp [hzs'] at hlen
    | @mul xs ys a b hxs hys ha hb =>
      have := List.length_pos_iff.mpr hxs; have := List.length_pos_iff.mpr hys
      refine ⟨xs.length, by omega, by rw [List.length_append]; omega, a, b,
        by simpa using ha, by simpa using hb, rfl⟩
  · rintro ⟨i, hi1, hil, a, b, ha, hb, hu⟩; subst hu; rw [← List.take_append_drop i zs]
    exact .mul (by rw [← List.length_pos_iff]; simp; omega)
      (by rw [← List.length_pos_iff]; simp; omega) ha hb
private theorem isAssocProd_pair_iff {x y u : L} : IsAssocProd [x, y] u ↔ u = x * y := by
  rw [isAssocProd_split_iff (by simp)]
  refine ⟨?_, fun h ↦ ⟨1, le_rfl, by simp, x, y, .single x, .single y, h⟩⟩
  rintro ⟨i, _, hil, a, b, ha, hb, rfl⟩; obtain rfl : i = 1 := by simp at hil; omega
  rw [isAssocProd_singleton_iff.mp ha, isAssocProd_singleton_iff.mp hb]
private theorem isAssocProd_triple_iff {x y z u : L} :
    IsAssocProd [x, y, z] u ↔ u = (x * y) * z ∨ u = x * (y * z) := by
  rw [isAssocProd_split_iff (by simp)]; refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨i, _, hil, a, b, ha, hb, rfl⟩
    rcases (by simp at hil; omega : i = 1 ∨ i = 2) with rfl | rfl <;>
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] at ha hb
    · rw [isAssocProd_singleton_iff.mp ha, isAssocProd_pair_iff.mp hb]; exact .inr rfl
    · rw [isAssocProd_pair_iff.mp ha, isAssocProd_singleton_iff.mp hb]; exact .inl rfl
  · rcases h with rfl | rfl; exacts
      [⟨2, by omega, by simp, x * y, z, isAssocProd_pair_iff.mpr rfl, .single z, rfl⟩,
       ⟨1, by omega, by simp, x, y * z, .single x, isAssocProd_pair_iff.mpr rfl, rfl⟩]
/-- Three elements `x, y, z` associate if and only if `(x * y) * z = x * (y * z)`. -/
theorem associates_three_iff (x y z : L) : Associates [x, y, z] ↔ (x * y) * z = x * (y * z) := by
  refine ⟨fun h ↦ h _ _ (isAssocProd_triple_iff.mpr (.inl rfl))
    (isAssocProd_triple_iff.mpr (.inr rfl)), fun hassoc u v hu hv ↦ ?_⟩
  rcases isAssocProd_triple_iff.mp hu with rfl | rfl <;>
    rcases isAssocProd_triple_iff.mp hv with rfl | rfl <;> simp only [hassoc]
/-- Four elements `w, x, y, z` associate if and only if all five Catalan parenthesizations
coincide: `w * (x * (y * z)) = w * ((x * y) * z) = (w * x) * (y * z) = (w * (x * y)) * z =
((w * x) * y) * z`. -/
theorem associates_four_iff (w x y z : L) : Associates [w, x, y, z] ↔
      w * (x * (y * z)) = w * ((x * y) * z) ∧ w * ((x * y) * z) = (w * x) * (y * z) ∧
      (w * x) * (y * z) = (w * (x * y)) * z ∧ (w * (x * y)) * z = ((w * x) * y) * z := by
  have p1 : IsAssocProd [w, x, y, z] (w * (x * (y * z))) :=
    .mul (by simp) (by simp) (.single _) (isAssocProd_triple_iff.mpr (.inr rfl))
  have p2 : IsAssocProd [w, x, y, z] (w * ((x * y) * z)) :=
    .mul (by simp) (by simp) (.single _) (isAssocProd_triple_iff.mpr (.inl rfl))
  have p3 : IsAssocProd [w, x, y, z] ((w * x) * (y * z)) :=
    .mul (by simp) (by simp) (isAssocProd_pair_iff.mpr rfl) (isAssocProd_pair_iff.mpr rfl)
  have p4 : IsAssocProd [w, x, y, z] ((w * (x * y)) * z) :=
    .mul (by simp) (by simp) (isAssocProd_triple_iff.mpr (.inr rfl)) (.single _)
  refine ⟨fun h ↦ ⟨h _ _ p1 p2, h _ _ p2 p3, h _ _ p3 p4, h.eq_leftAssocProd p4⟩,
    fun ⟨h12, h23, h34, h45⟩ u v hu hv ↦ ?_⟩
  have hc (t) (ht : IsAssocProd [w, x, y, z] t) : t = ((w * x) * y) * z := by
    rcases (isAssocProd_split_iff (by simp)).mp ht with ⟨i, _, hil, a, b, ha, hb, rfl⟩
    rcases (by simp at hil; omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl <;>
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] at ha hb
    · rw [isAssocProd_singleton_iff.mp ha]; rcases isAssocProd_triple_iff.mp hb with rfl | rfl
      exacts [h23.trans (h34.trans h45), h12.trans (h23.trans (h34.trans h45))]
    · rw [isAssocProd_pair_iff.mp ha, isAssocProd_pair_iff.mp hb]; exact h34.trans h45
    · rw [isAssocProd_singleton_iff.mp hb]; rcases isAssocProd_triple_iff.mp ha with rfl | rfl
      exacts [rfl, h45]
  exact (hc u hu).trans (hc v hv).symm
private theorem associates_three_leftAssocProd {xs ys zs : List L}
    (hxs : xs ≠ []) (hys : ys ≠ []) (hzs : zs ≠ []) (hassoc : Associates ((xs ++ ys) ++ zs)) :
    (leftAssocProd xs * leftAssocProd ys) * leftAssocProd zs = leftAssocProd xs *
      (leftAssocProd ys * leftAssocProd zs) := by
  have p {ws : List L} (hw : ws ≠ []) := leftAssocProd_isAssocProd hw
  refine hassoc _ _ (.mul (List.append_ne_nil_of_left_ne_nil hxs ys) hzs
    (.mul hxs hys (p hxs) (p hys)) (p hzs)) ?_
  rw [List.append_assoc]; exact .mul hxs (List.append_ne_nil_of_left_ne_nil hys zs) (p hxs)
    (.mul hys hzs (p hys) (p hzs))
end Main
/-! ### Definition 6.2 & Lemma 6.3: Bounded Diassociativity `H(n)` -/
/-- Property `H(n)` (Definition 6.2): every length-`n` sequence in `{1, a, a⁻¹, b, b⁻¹}`
associates. -/
def HasBoundedDiassoc (L : Type*) [Loop L] (n : ℕ) : Prop :=
  ∀ a b : L, ∀ xs : List L, xs.length = n → (∀ x ∈ xs,
    x ∈ ({1, a, leftInv a, b, leftInv b} : Set L)) → Associates xs
private abbrev genSet {L : Type*} [Loop L] (a b : L) : Set L := {1, a, leftInv a, b, leftInv b}
section BoundedDiassociativity
variable {L : Type*} [Loop L]
/-- Downward monotonicity of `H(n)` (Lemma 6.3, part 1). -/
theorem HasBoundedDiassoc.mono {n : ℕ} (h : HasBoundedDiassoc L n) {m : ℕ} (hmn : m ≤ n) :
    HasBoundedDiassoc L m := by
  intro a b xs hlen hmem u v hu hv; let pad : List L := List.replicate (n - m) (1 : L)
  have hassoc := h a b (xs ++ pad) (by simp [pad, hlen, Nat.add_sub_of_le hmn]) fun x hx ↦
    (List.mem_append.mp hx).elim (hmem x) fun h' ↦ by simp [(List.mem_replicate.mp h').2]
  by_cases hnm : n - m = 0
  · simp only [pad, hnm, List.replicate_zero, List.append_nil] at hassoc; exact hassoc u v hu hv
  · have hpad : pad ≠ [] := by simp [pad, hnm]
    exact Quasigroup.mul_right_cancel (hassoc (u * leftAssocProd pad) (v * leftAssocProd pad)
      (.mul (isAssocProd_ne_nil hu) hpad hu (leftAssocProd_isAssocProd hpad))
      (.mul (isAssocProd_ne_nil hu) hpad hv (leftAssocProd_isAssocProd hpad)))
private theorem ip_leftInv_cancel (hip : HasInverseProperty L) (u w : L) :
    u * (leftInv u * w) = w := by have h := hip.1 (leftInv u) w; rwa [hip.leftInv_leftInv] at h
private theorem ip_rightInv_cancel (hip : HasInverseProperty L) (u w : L) :
    (w * leftInv u) * u = w := by
  have h := hip.2 (leftInv u) w; rwa [← hip.leftInv_eq_rightInv, hip.leftInv_leftInv] at h
private theorem associates_of_subloop {S : Set L} (hS : IsSubloop S)
    (hassoc : ∀ x y z : L, x ∈ S → y ∈ S → z ∈ S → (x * y) * z = x * (y * z))
    {xs : List L} (hmem : ∀ x ∈ xs, x ∈ S) : Associates xs := by
  have hS_mem {ys : List L} (hm : ∀ y ∈ ys, y ∈ S) : leftAssocProd ys ∈ S := by
    induction ys using List.reverseRecOn with
    | nil => exact hS.one_mem
    | append_singleton zs z ih =>
      by_cases hzs : zs = []; · subst hzs; exact hm z (by simp)
      · rw [leftAssocProd_append_singleton hzs z]
        exact hS.mul_mem (ih fun x hx ↦ hm x (List.mem_append_left _ hx)) (hm z (by simp))
  have hmul {xs ys : List L} (hxs : xs ≠ []) (hmx : ∀ x ∈ xs, x ∈ S) (hmy : ∀ y ∈ ys, y ∈ S) :
      leftAssocProd xs * leftAssocProd ys = leftAssocProd (xs ++ ys) := by
    induction ys using List.reverseRecOn with
    | nil => simp
    | append_singleton ys' y ih =>
      have hy := hmy y (by simp); have hys' := fun z hz ↦ hmy z (List.mem_append_left _ hz)
      by_cases hye : ys' = []
      · subst hye; rw [List.nil_append, leftAssocProd_singleton, leftAssocProd_append_singleton hxs]
      · rw [leftAssocProd_append_singleton hye y, ← hassoc _ _ y (hS_mem hmx) (hS_mem hys') hy,
          ih hys', ← List.append_assoc,
          leftAssocProd_append_singleton (List.append_ne_nil_of_left_ne_nil hxs ys') y]
  have hc (ys) (hys : ∀ x ∈ ys, x ∈ S) (u) (hu : IsAssocProd ys u) : u = leftAssocProd ys := by
    induction hu with
    | single _ => rfl
    | @mul as bs _ _ has hbs _ _ ia ib =>
      rw [ia fun x hx ↦ hys x (List.mem_append_left _ hx),
        ib fun x hx ↦ hys x (List.mem_append_right _ hx),
        hmul has (fun x hx ↦ hys x (List.mem_append_left _ hx))
          (fun x hx ↦ hys x (List.mem_append_right _ hx))]
  exact fun u v hu hv ↦ (hc xs hmem u hu).trans (hc xs hmem v hv).symm
private theorem leftInv_mem_genSet {a b x : L} (hip : HasInverseProperty L)
    (hx : x ∈ genSet a b) : leftInv x ∈ genSet a b := by
  simp only [genSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl; exacts [.inl leftInv_one, .inr (.inr (.inl rfl)),
    .inr (.inl (hip.leftInv_leftInv a)), .inr (.inr (.inr (.inr rfl))),
    .inr (.inr (.inr (.inl (hip.leftInv_leftInv b))))]
private theorem leftInv_leftAssocProd_of_bounded (hip : HasInverseProperty L)
    {n : ℕ} (hn : HasBoundedDiassoc L n) (a b : L) {xs : List L} (hxs : xs ≠ [])
    (hlen : xs.length ≤ n) (hmem : ∀ x ∈ xs, x ∈ genSet a b) :
    leftInv (leftAssocProd xs) = leftAssocProd (xs.reverse.map leftInv) := by
  induction xs using List.reverseRecOn with
  | nil => exact absurd rfl hxs
  | append_singleton ys y ih =>
    have hy_mem := hmem y (by simp); by_cases hys : ys = []; · subst hys; simp
    · have hys_mem := fun x hx ↦ hmem x (List.mem_append_left _ hx)
      rw [leftAssocProd_append_singleton hys y, hip.leftInv_mul_rev,
        ih hys (by simp at hlen; omega) hys_mem, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons]
      have htot : ∀ x ∈ leftInv y :: ys.reverse.map leftInv, x ∈ genSet a b := fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx; · exact leftInv_mem_genSet hip hy_mem
        · rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
          exact leftInv_mem_genSet hip (hys_mem z (List.mem_reverse.mp hz))
      simpa using (hn.mono (by simpa using hlen) a b (leftInv y :: ys.reverse.map leftInv) rfl
        htot).mul_eq (xs := [leftInv y]) (ys := ys.reverse.map leftInv) (List.cons_ne_nil _ [])
        (by simp [hys])
/-- In an IP loop `L`, diassociativity is equivalent to `HasBoundedDiassoc L n` holding for
all `n : ℕ` (Lemma 6.3, part 2). -/
theorem isDiassociative_iff_forall_hasBoundedDiassoc (hip : HasInverseProperty L) :
    IsDiassociative L ↔ ∀ n : ℕ, HasBoundedDiassoc L n := by
  refine ⟨fun hd n a b xs _ hmem ↦ ?_, fun hall a b ↦ ?_⟩
  · let S := subloopClosure ({a, b} : Set L); have hS : IsSubloop S := isSubloop_subloopClosure _
    refine associates_of_subloop hS (hd a b) fun x hx ↦ ?_
    have hxm := hmem x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxm
    rcases hxm with rfl | rfl | rfl | rfl | rfl; exacts [hS.one_mem,
      subset_subloopClosure _ (by simp), hS.rdiv_mem hS.one_mem (subset_subloopClosure _ (by simp)),
      subset_subloopClosure _ (by simp), hS.rdiv_mem hS.one_mem (subset_subloopClosure _ (by simp))]
  · let T := {u : L | ∃ xs : List L, xs ≠ [] ∧ (∀ x ∈ xs, x ∈ genSet a b) ∧ leftAssocProd xs = u}
    have hmem_T {xs} (hxs : xs ≠ []) (hmx : ∀ x ∈ xs, x ∈ genSet a b) : leftAssocProd xs ∈ T :=
      ⟨xs, hxs, hmx, rfl⟩
    have hmul_T {u v : L} (hu : u ∈ T) (hv : v ∈ T) : u * v ∈ T := by
      rcases hu with ⟨xs, hxs, hmx, rfl⟩; rcases hv with ⟨ys, hys, hmy, rfl⟩
      have hxy := fun z hz ↦ (List.mem_append.mp hz).elim (hmx z) (hmy z)
      exact ⟨xs ++ ys, List.append_ne_nil_of_left_ne_nil hxs ys, hxy,
        ((hall (xs ++ ys).length a b (xs ++ ys) rfl hxy).mul_eq hxs hys).symm⟩
    have hinv_T {u : L} (hu : u ∈ T) : leftInv u ∈ T := by
      rcases hu with ⟨xs, hxs, hmx, rfl⟩
      rw [leftInv_leftAssocProd_of_bounded hip (hall xs.length) a b hxs le_rfl hmx]
      refine hmem_T (by simp [hxs]) fun z hz ↦ ?_; rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
      exact leftInv_mem_genSet hip (hmx w (List.mem_reverse.mp hw))
    have hT : IsSubloop T := ⟨hmem_T (List.cons_ne_nil 1 []) (by simp [genSet]),
      fun _ _ hu hv ↦ hmul_T hu hv, fun u v hu hv ↦ by
        rw [Quasigroup.ldiv_eq_iff.mpr (ip_leftInv_cancel hip u v)]; exact hmul_T (hinv_T hu) hv,
      fun u v hu hv ↦ by
        rw [Quasigroup.rdiv_eq_iff.mpr (ip_rightInv_cancel hip v u)]; exact hmul_T hu (hinv_T hv)⟩
    have hab : ({a, b} : Set L) ⊆ T := fun z hz ↦ by
      rcases (by simpa using hz : z = a ∨ z = b) with hz | hz <;> rw [hz]
      exacts [hmem_T (List.cons_ne_nil a []) (by simp [genSet]),
        hmem_T (List.cons_ne_nil b []) (by simp [genSet])]
    have hsub := subloopClosure_minimal hT hab; intro u v w hu hv hw
    obtain ⟨xs, hxs, hmx, rfl⟩ := hsub hu; obtain ⟨ys, hys, hmy, rfl⟩ := hsub hv
    obtain ⟨zs, hzs, hmz, rfl⟩ := hsub hw
    exact associates_three_leftAssocProd hxs hys hzs (hall _ a b ((xs ++ ys) ++ zs) rfl fun z hz ↦
      (List.mem_append.mp hz).elim (fun h ↦ (List.mem_append.mp h).elim (hmx z) (hmy z)) (hmz z))
private theorem assoc_pair_left (hip : HasInverseProperty L) (halt : IsAlternative L)
    (c : L) {x y z : L} (hx : x = c ∨ x = leftInv c) (hy : y = c ∨ y = leftInv c) :
    (x * y) * z = x * (y * z) := by
  have h2 := hip.hasTwoSidedInverses; rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    rw [hx, hy]; exacts [(halt.1 c z).symm,
      by rw [h2.mul_leftInv, one_mul, ip_leftInv_cancel hip c z],
      by rw [leftInv_mul, one_mul, hip.1 c z], (halt.1 (leftInv c) z).symm]
private theorem assoc_pair_right (hip : HasInverseProperty L) (halt : IsAlternative L)
    (c : L) {x y z : L} (hy : y = c ∨ y = leftInv c) (hz : z = c ∨ z = leftInv c) :
    (x * y) * z = x * (y * z) := by
  have h2 := hip.hasTwoSidedInverses; rcases hy with hy | hy <;> rcases hz with hz | hz <;>
    rw [hy, hz]; exacts [halt.2 x c,
      by rw [h2.mul_leftInv, mul_one, hip.leftInv_eq_rightInv c]; exact hip.2 c x,
      by rw [leftInv_mul, mul_one]; exact ip_rightInv_cancel hip c x, halt.2 x (leftInv c)]
private theorem assoc_pair_outer (hip : HasInverseProperty L) (hflex : IsFlexible L)
    (c : L) {x y z : L} (hx : x = c ∨ x = leftInv c) (hz : z = c ∨ z = leftInv c) :
    (x * y) * z = x * (y * z) := by
  have hfi (u w : L) : (u * w) * leftInv u = u * (w * leftInv u) := by
    apply Quasigroup.mul_right_cancel (x := u)
    rw [ip_rightInv_cancel hip u (u * w), hflex u (w * leftInv u), ip_rightInv_cancel hip u w]
  rcases hx with hx | hx <;> rcases hz with hz | hz <;> rw [hx, hz]; exacts [hflex c y, hfi c y,
    by have h1 := hfi (leftInv c) y; rwa [hip.leftInv_leftInv] at h1, hflex (leftInv c) y]
/-- In an IP loop `L`, `HasBoundedDiassoc L 3` holds if and only if `L` is flexible and
alternative (Lemma 6.3, part 3). -/
theorem hasBoundedDiassoc_three_iff (hip : HasInverseProperty L) :
    HasBoundedDiassoc L 3 ↔ IsFlexible L ∧ IsAlternative L := by
  refine ⟨fun h3 ↦ ⟨fun a b ↦ (associates_three_iff a b a).mp (h3 a b [a, b, a] rfl (by simp)),
    ⟨fun a b ↦ ((associates_three_iff a a b).mp (h3 a b [a, a, b] rfl (by simp))).symm,
     fun a b ↦ (associates_three_iff a b b).mp (h3 a b [a, b, b] rfl (by simp))⟩⟩,
    fun ⟨hflex, halt⟩ a b xs hlen hmem ↦ ?_⟩
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, ws⟩⟩⟩⟩ <;> simp at hlen; rw [associates_three_iff]
  have hx := hmem x (by simp); have hy := hmem y (by simp); have hz := hmem z (by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  rcases hx with rfl | hx; · simp
  rcases hy with rfl | hy; · simp
  rcases hz with rfl | hz; · simp
  have hbin : ∀ t : L, t = a ∨ t = leftInv a ∨ t = b ∨ t = leftInv b →
      (t = a ∨ t = leftInv a) ∨ (t = b ∨ t = leftInv b) := fun t ht ↦ by tauto
  rcases hbin x hx with hxa | hxb <;> rcases hbin y hy with hya | hyb <;>
    rcases hbin z hz with hza | hzb; exacts
    [assoc_pair_left hip halt a hxa hya, assoc_pair_left hip halt a hxa hya,
     assoc_pair_outer hip hflex a hxa hza, assoc_pair_right hip halt b hyb hzb,
     assoc_pair_right hip halt a hya hza, assoc_pair_outer hip hflex b hxb hzb,
     assoc_pair_left hip halt b hxb hyb, assoc_pair_left hip halt b hxb hyb]
/-! ### Definition 6.4: Strongly Associating Sets and Triples `SA(x, y, z)` -/
/-- A subset `X` of `L` *strongly associates* (Definition 6.4) if `(x * y) * z = x * (y * z)`
for all `x, y, z ∈ X ∪ leftInv '' X`. -/
def SetStronglyAssociates (X : Set L) : Prop :=
  ∀ x y z : L, x ∈ X ∪ leftInv '' X → y ∈ X ∪ leftInv '' X → z ∈ X ∪ leftInv '' X →
    (x * y) * z = x * (y * z)
/-- Three elements `x, y, z` *strongly associate* (`SA(x, y, z)`) if `{x, y, z}` strongly
associates. -/
def StronglyAssociates (x y z : L) : Prop := SetStronglyAssociates ({x, y, z} : Set L)
/-- Any triple `(x, y, z)` that strongly associates satisfies `(x * y) * z = x * (y * z)`. -/
theorem StronglyAssociates.assoc {x y z : L} (h : StronglyAssociates x y z) :
    (x * y) * z = x * (y * z) := h x y z (.inl (by simp)) (.inl (by simp)) (.inl (by simp))
/-- Symmetry of `StronglyAssociates` under swapping the first two arguments. -/
theorem StronglyAssociates.perm12 {x y z : L} (h : StronglyAssociates x y z) :
    StronglyAssociates y x z := by
  rwa [StronglyAssociates, show ({y, x, z} : Set L) = {x, y, z} by ext w; simp; tauto]
/-- Symmetry of `StronglyAssociates` under swapping the last two arguments. -/
theorem StronglyAssociates.perm23 {x y z : L} (h : StronglyAssociates x y z) :
    StronglyAssociates x z y := by
  rwa [StronglyAssociates, show ({x, z, y} : Set L) = {x, y, z} by ext w; simp; tauto]
/-- Symmetry of `StronglyAssociates` under swapping the first and third arguments. -/
theorem StronglyAssociates.perm13 {x y z : L} (h : StronglyAssociates x y z) :
    StronglyAssociates z y x := ((h.perm12).perm23).perm12
/-- In an IP loop, `SA(x, y, z)` implies `SA(leftInv x, y, z)`. -/
theorem StronglyAssociates.inv_left (hip : HasInverseProperty L) {x y z : L}
    (h : StronglyAssociates x y z) : StronglyAssociates (leftInv x) y z := by
  have hs : ({leftInv x, y, z} : Set L) ∪ leftInv '' ({leftInv x, y, z} : Set L) =
      ({x, y, z} : Set L) ∪ leftInv '' ({x, y, z} : Set L) := by
    ext w; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
      exists_eq_or_imp, exists_eq_left, hip.leftInv_leftInv]; tauto
  exact fun u v w hu hv hw ↦ h u v w (hs ▸ hu) (hs ▸ hv) (hs ▸ hw)
/-- In an IP loop, `SA(x, y, z)` implies `SA(x, leftInv y, z)`. -/
theorem StronglyAssociates.inv_mid (hip : HasInverseProperty L) {x y z : L}
    (h : StronglyAssociates x y z) : StronglyAssociates x (leftInv y) z :=
  ((h.perm12).inv_left hip).perm12
/-- In an IP loop, `SA(x, y, z)` implies `SA(x, y, leftInv z)`. -/
theorem StronglyAssociates.inv_right (hip : HasInverseProperty L) {x y z : L}
    (h : StronglyAssociates x y z) : StronglyAssociates x y (leftInv z) :=
  ((h.perm13).inv_left hip).perm13
private theorem stronglyAssociates_of_subset_gen (hip : HasInverseProperty L)
    (hflex : IsFlexible L) (halt : IsAlternative L) {a b u v w : L}
    (hsub : ∀ t ∈ ({u, v, w} : Set L) ∪ leftInv '' ({u, v, w} : Set L), t ∈ genSet a b) :
    StronglyAssociates u v w := by
  have h3 := (hasBoundedDiassoc_three_iff hip).mpr ⟨hflex, halt⟩; intro x y z hx hy hz
  refine (associates_three_iff x y z).mp (h3 a b [x, y, z] rfl fun t ht ↦ ?_)
  rcases (by simpa using ht : t = x ∨ t = y ∨ t = z) with ht | ht | ht <;> rw [ht]
  exacts [hsub x hx, hsub y hy, hsub z hz]
/-- In an alternative, flexible IP loop, `{a, b, 1}` strongly associates. -/
theorem stronglyAssociates_one (hip : HasInverseProperty L) (hflex : IsFlexible L)
    (halt : IsAlternative L) (a b : L) : StronglyAssociates a b 1 :=
  stronglyAssociates_of_subset_gen hip hflex halt fun t ht ↦ by
    simp only [genSet, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
      exists_eq_or_imp, exists_eq_left, leftInv_one] at ht ⊢; tauto
/-- In an alternative, flexible IP loop, `{a, b, b}` strongly associates. -/
theorem stronglyAssociates_self_right (hip : HasInverseProperty L) (hflex : IsFlexible L)
    (halt : IsAlternative L) (a b : L) : StronglyAssociates a b b :=
  stronglyAssociates_of_subset_gen hip hflex halt fun t ht ↦ by
    simp only [genSet, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
      exists_eq_or_imp, exists_eq_left] at ht ⊢; tauto
private theorem associates_three_rev_iff (hip : HasInverseProperty L) (x y z : L) :
    Associates [x, y, z] ↔ Associates [leftInv z, leftInv y, leftInv x] := by
  rw [associates_three_iff, associates_three_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [hip.leftInv_mul_rev] using (congrArg leftInv h).symm
  · simpa only [hip.leftInv_mul_rev, hip.leftInv_leftInv] using (congrArg leftInv h).symm
/-- Predicate asserting all 8 sign choices `(±u, ±v, ±w)` associate. -/
def SignedTripleAssociates (u v w : L) : Prop :=
  Associates [u, v, w] ∧ Associates [leftInv u, v, w] ∧
  Associates [u, leftInv v, w] ∧ Associates [u, v, leftInv w] ∧
  Associates [leftInv u, leftInv v, w] ∧ Associates [leftInv u, v, leftInv w] ∧
  Associates [u, leftInv v, leftInv w] ∧ Associates [leftInv u, leftInv v, leftInv w]
private theorem signedTripleAssociates_rev (hip : HasInverseProperty L) {u v w : L}
    (h : SignedTripleAssociates u v w) : SignedTripleAssociates w v u := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have r {a b c} (habc : Associates [a, b, c]) := (associates_three_rev_iff hip a b c).mp habc
  have i := hip.leftInv_leftInv
  exact ⟨by simpa only [i] using r h8, by simpa only [i] using r h5, by simpa only [i] using r h6,
    by simpa only [i] using r h7, by simpa only [i] using r h2, by simpa only [i] using r h3,
    by simpa only [i] using r h4, r h1⟩
private theorem signedTripleAssociates_mem {u v w x y z : L} (h : SignedTripleAssociates u v w)
    (hx : x = u ∨ x = leftInv u) (hy : y = v ∨ y = leftInv v) (hz : z = w ∨ z = leftInv w) :
    (x * y) * z = x * (y * z) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; rw [← associates_three_iff]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  exacts [h1, h4, h3, h7, h2, h6, h5, h8]
/-- In an alternative, flexible IP loop, the `6 × 8 = 48` mixed equations of `SA(a, b, c)`
reduce by inverse reversal `A(x, y, z) ↔ A(z⁻¹, y⁻¹, x⁻¹)` to `3 × 8 = 24` equations. -/
theorem stronglyAssociates_iff_twentyFour (hip : HasInverseProperty L) (hflex : IsFlexible L)
    (halt : IsAlternative L) (a b c : L) :
    StronglyAssociates a b c ↔ SignedTripleAssociates a b c ∧ SignedTripleAssociates a c b ∧
      SignedTripleAssociates b a c := by
  refine ⟨fun hsa ↦ ?_, fun ⟨habc, hacb, hbac⟩ x y z hx hy hz ↦ ?_⟩
  · have hmk (u v w : L) (hu : u ∈ ({a, b, c} : Set L) := by simp)
        (hv : v ∈ ({a, b, c} : Set L) := by simp) (hw : w ∈ ({a, b, c} : Set L) := by simp) :
        SignedTripleAssociates u v w := by
      have hi {t} (ht : t ∈ ({a, b, c} : Set L)) :
          leftInv t ∈ ({a, b, c} : Set L) ∪ leftInv '' ({a, b, c} : Set L) := Or.inr ⟨t, ht, rfl⟩
      have a3 {x y z} (hx) (hy) (hz) := (associates_three_iff x y z).mpr (hsa x y z hx hy hz)
      exact ⟨a3 (.inl hu) (.inl hv) (.inl hw), a3 (hi hu) (.inl hv) (.inl hw),
        a3 (.inl hu) (hi hv) (.inl hw), a3 (.inl hu) (.inl hv) (hi hw),
        a3 (hi hu) (hi hv) (.inl hw), a3 (hi hu) (.inl hv) (hi hw),
        a3 (.inl hu) (hi hv) (hi hw), a3 (hi hu) (hi hv) (hi hw)⟩
    exact ⟨hmk a b c, hmk a c b, hmk b a c⟩
  · have hcba := signedTripleAssociates_rev hip habc
    have hbca := signedTripleAssociates_rev hip hacb
    have hcab := signedTripleAssociates_rev hip hbac
    have hsplit : ∀ t ∈ ({a, b, c} : Set L) ∪ leftInv '' ({a, b, c} : Set L),
        (t = a ∨ t = leftInv a) ∨ (t = b ∨ t = leftInv b) ∨ (t = c ∨ t = leftInv c) := fun t ht ↦ by
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
        exists_eq_or_imp, exists_eq_left] at ht ⊢; tauto
    rcases hsplit x hx with hxa | hxb | hxc <;> rcases hsplit y hy with hya | hyb | hyc <;>
      rcases hsplit z hz with hza | hzb | hzc
    all_goals first
      | exact assoc_pair_left hip halt _ ‹_› ‹_› | exact assoc_pair_right hip halt _ ‹_› ‹_›
      | exact assoc_pair_outer hip hflex _ ‹_› ‹_›
      | exact signedTripleAssociates_mem habc ‹_› ‹_› ‹_›
      | exact signedTripleAssociates_mem hacb ‹_› ‹_› ‹_›
      | exact signedTripleAssociates_mem hbac ‹_› ‹_› ‹_›
      | exact signedTripleAssociates_mem hbca ‹_› ‹_› ‹_›
      | exact signedTripleAssociates_mem hcab ‹_› ‹_› ‹_›
      | exact signedTripleAssociates_mem hcba ‹_› ‹_› ‹_›
end BoundedDiassociativity
/-! ### Definition 6.5: Stepping-Up Loops -/
/-- A *stepping-up loop* (`\label{def:step}`, Definition 6.5) is an alternative, flexible IP loop
`L` satisfying `SA(x, y, z) → SA(x, y, y * z)` for all `x, y, z : L`. -/
def IsSteppingUp (L : Type*) [Loop L] : Prop :=
  HasInverseProperty L ∧ IsAlternative L ∧ IsFlexible L ∧
    ∀ x y z : L, StronglyAssociates x y z → StronglyAssociates x y (y * z)
section SteppingUpDef
variable {L : Type*} [Loop L]
/-- A stepping-up loop has the inverse property. -/
theorem IsSteppingUp.hasInverseProperty (h : IsSteppingUp L) : HasInverseProperty L := h.1
/-- A stepping-up loop is alternative. -/
theorem IsSteppingUp.isAlternative (h : IsSteppingUp L) : IsAlternative L := h.2.1
/-- A stepping-up loop is flexible. -/
theorem IsSteppingUp.isFlexible (h : IsSteppingUp L) : IsFlexible L := h.2.2.1
/-- Stepping-up axiom `SA(x, y, z) → SA(x, y, y * z)`. -/
theorem IsSteppingUp.step_mul_right (h : IsSteppingUp L) {x y z : L}
    (hsa : StronglyAssociates x y z) : StronglyAssociates x y (y * z) := h.2.2.2 x y z hsa
/-- Derived stepping-up rule `SA(x, y, z) → SA(x, y, leftInv y * z)`. -/
theorem IsSteppingUp.step_leftInv_mul_right (h : IsSteppingUp L) {x y z : L}
    (hsa : StronglyAssociates x y z) : StronglyAssociates x y (leftInv y * z) := by
  have h1 := (h.step_mul_right (hsa.inv_mid h.1)).inv_mid h.1; rwa [h.1.leftInv_leftInv] at h1
/-- Derived stepping-up rule `SA(x, y, z) → SA(x, y, z * y)`. -/
theorem IsSteppingUp.step_mul_left (h : IsSteppingUp L) {x y z : L}
    (hsa : StronglyAssociates x y z) : StronglyAssociates x y (z * y) := by
  have h1 := ((h.step_mul_right ((hsa.inv_mid h.1).inv_right h.1)).inv_mid h.1).inv_right h.1
  rwa [h.1.leftInv_leftInv, ← h.1.leftInv_mul_rev z y, h.1.leftInv_leftInv] at h1
/-- Derived stepping-up rule `SA(x, y, z) → SA(x, y, z * leftInv y)`. -/
theorem IsSteppingUp.step_mul_leftInv_right (h : IsSteppingUp L) {x y z : L}
    (hsa : StronglyAssociates x y z) : StronglyAssociates x y (z * leftInv y) := by
  have h1 := (h.step_mul_left (hsa.inv_mid h.1)).inv_mid h.1; rwa [h.1.leftInv_leftInv] at h1
/-- Derived stepping-up rule `SA(x, y, z) → SA(leftInv x, leftInv y, leftInv y * leftInv z)`. -/
theorem IsSteppingUp.step_inv_inv_mul (h : IsSteppingUp L) {x y z : L}
    (hsa : StronglyAssociates x y z) : StronglyAssociates (leftInv x) (leftInv y)
      (leftInv y * leftInv z) := h.step_mul_right (((hsa.inv_left h.1).inv_mid h.1).inv_right h.1)
/-- Derived stepping-up rule `SA(x, y, z) → SA(x, x * y, z)`. -/
theorem IsSteppingUp.step_mid_mul_left (h : IsSteppingUp L) {x y z : L}
    (hsa : StronglyAssociates x y z) : StronglyAssociates x (x * y) z :=
  ((h.step_mul_right (hsa.perm13.perm23)).perm23).perm13
/-- Derived stepping-up rule `SA(x, y, z) → SA(x, leftInv x * y, z)`. -/
theorem IsSteppingUp.step_mid_leftInv_mul (h : IsSteppingUp L) {x y z : L}
    (hsa : StronglyAssociates x y z) : StronglyAssociates x (leftInv x * y) z := by
  have h1 := (h.step_mid_mul_left (hsa.inv_left h.1)).inv_left h.1; rwa [h.1.leftInv_leftInv] at h1
private theorem moufang_assoc_swap23 (hm : IsMoufang L) {x y z : L}
    (h : (x * y) * z = x * (y * z)) : (x * z) * y = x * (z * y) := by
  have hip := hm.hasInverseProperty; have hsuf : IsSUF L := hm.isUniversallyFlexible.isSUF
  have h1 : y * (x * (y * (z * y))) = (y * x) * (y * (z * y)) := by
    calc y * (x * (y * (z * y))) = y * (((x * y) * z) * y) := by rw [isMoufang_iff_N1.mp hm x y z]
      _ = y * ((x * (y * z)) * y) := by rw [h]
      _ = (y * x) * ((y * z) * y) := isMoufang_iff_M2.mp hm y x (y * z)
      _ = (y * x) * (y * (z * y)) := by rw [hm.flexible y z]
  have h2 := (leftSUF_assoc_iff_assoc_ldiv_right hsuf.1 y x (y * (z * y))).mp h1
  rw [Quasigroup.ldiv_eq_iff.mpr (ip_leftInv_cancel hip y (y * (z * y))), hip.1 y (z * y)] at h2
  exact Quasigroup.mul_left_cancel (by rw [← hm.flexible y (x * z), isMoufang_iff_M1.mp hm, ← h2])
private theorem moufang_assoc_swap12 (hm : IsMoufang L) {x y z : L}
    (h : (x * y) * z = x * (y * z)) : (y * x) * z = y * (x * z) := by
  have r := associates_three_rev_iff hm.hasInverseProperty; rw [← associates_three_iff] at h ⊢
  exact (r _ _ _).mpr ((associates_three_iff _ _ _).mpr
    (moufang_assoc_swap23 hm ((associates_three_iff _ _ _).mp ((r _ _ _).mp h))))
private theorem moufang_assoc_inv_left (hm : IsMoufang L) {x y z : L}
    (h : (x * y) * z = x * (y * z)) : (leftInv x * y) * z = leftInv x * (y * z) := by
  have hip := hm.hasInverseProperty; have hsuf : IsSUF L := hm.isUniversallyFlexible.isSUF
  have h1 := (leftSUF_assoc_iff_assoc_ldiv_right hsuf.1 x y z).mp h.symm
  rw [Quasigroup.ldiv_eq_iff.mpr (ip_leftInv_cancel hip x z)] at h1
  have h2 := moufang_assoc_swap12 hm h1; apply Quasigroup.mul_left_cancel (x := x)
  calc x * ((leftInv x * y) * z)
      = x * ((leftInv x * y) * (x * (leftInv x * z))) := by rw [ip_leftInv_cancel hip x z]
    _ = ((x * (leftInv x * y)) * x) * (leftInv x * z) := hm x (leftInv x * y) (leftInv x * z)
    _ = (y * x) * (leftInv x * z) := by rw [ip_leftInv_cancel hip x y]
    _ = y * (x * (leftInv x * z)) := h2
    _ = y * z := by rw [ip_leftInv_cancel hip x z]
    _ = x * (leftInv x * (y * z)) := (ip_leftInv_cancel hip x (y * z)).symm
/-- Every Moufang loop is a stepping-up loop (Section 6, remark after Definition 6.5). -/
theorem IsMoufang.isSteppingUp (hm : IsMoufang L) : IsSteppingUp L := by
  have hip := hm.hasInverseProperty; have hsuf : IsSUF L := hm.isUniversallyFlexible.isSUF
  have a3 {x y z : L} (h : (x * y) * z = x * (y * z)) := (associates_three_iff x y z).mpr h
  have hi1 {a b c : L} (h : (a * b) * c = a * (b * c)) := moufang_assoc_inv_left hm h
  have hi2 {a b c : L} (h : (a * b) * c = a * (b * c)) :=
    moufang_assoc_swap12 hm (hi1 (moufang_assoc_swap12 hm h))
  have hi3 {a b c : L} (h : (a * b) * c = a * (b * c)) :=
    moufang_assoc_swap23 hm (hi2 (moufang_assoc_swap23 hm h))
  have hsg {a b c : L} (h) : SignedTripleAssociates a b c := ⟨a3 h, a3 (hi1 h), a3 (hi2 h),
    a3 (hi3 h), a3 (hi1 (hi2 h)), a3 (hi1 (hi3 h)), a3 (hi2 (hi3 h)), a3 (hi1 (hi2 (hi3 h)))⟩
  have hsa {u v w : L} (h) : StronglyAssociates u v w :=
    (stronglyAssociates_iff_twentyFour hip hm.isFlexible hm.isAlternative u v w).mpr
      ⟨hsg h, hsg (moufang_assoc_swap23 hm h), hsg (moufang_assoc_swap12 hm h)⟩
  exact ⟨hip, hm.isAlternative, hm.isFlexible, fun x y z h ↦ (hsa
    ((leftSUF_assoc_iff_assoc_mul_left hsuf.1 y x z).mp ((h.perm12).assoc).symm)).perm12⟩
/-! ### Lemma 6.6: Every Stepping-Up Loop Is Diassociative -/
private theorem take_add_one_eq {α : Type*} {xs : List α} {i : ℕ} (hi : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [xs[i]] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [List.length_cons] at hi; rw [List.take_succ_cons, ih (by omega)]; rfl
private theorem drop_eq_cons {α : Type*} {xs : List α} {i : ℕ} (hi : i < xs.length) :
    xs.drop i = xs[i] :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [List.length_cons] at hi; rw [List.drop_succ_cons, ih (by omega)]; rfl
private theorem stronglyAssociates_of_mem_gen_two (hip : HasInverseProperty L) {a b w u v : L}
    (h : StronglyAssociates a b w) (hu : u = a ∨ u = leftInv a ∨ u = b ∨ u = leftInv b)
    (hv : v = a ∨ v = leftInv a ∨ v = b ∨ v = leftInv b) : StronglyAssociates u v w := by
  have hp {c : L} (hc : c = a ∨ c = leftInv a ∨ c = b ∨ c = leftInv b) :
      c ∈ ({a, b, w} : Set L) ∪ leftInv '' ({a, b, w} : Set L) ∧
      leftInv c ∈ ({a, b, w} : Set L) ∪ leftInv '' ({a, b, w} : Set L) := by
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
        exists_eq_or_imp, exists_eq_left, hip.leftInv_leftInv] <;> constructor <;> tauto
  have hm {t : L} (ht : t ∈ ({u, v, w} : Set L) ∪ leftInv '' ({u, v, w} : Set L)) :
      t ∈ ({a, b, w} : Set L) ∪ leftInv '' ({a, b, w} : Set L) := by
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
      exists_eq_or_imp, exists_eq_left] at ht
    rcases ht with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    exacts [(hp hu).1, (hp hv).1, .inl (by simp), (hp hu).2, (hp hv).2, .inr ⟨w, by simp, rfl⟩]
  exact fun x y z hx hy hz ↦ h x y z (hm hx) (hm hy) (hm hz)
private theorem stronglyAssociates_of_hasBoundedDiassoc (hstep : IsSteppingUp L)
    {n : ℕ} (hn : HasBoundedDiassoc L n) (a b : L) (xs ys zs : List L)
    (hxs : ∀ x ∈ xs, x ∈ genSet a b) (hys : ∀ x ∈ ys, x ∈ genSet a b)
    (hzs : ∀ x ∈ zs, x ∈ genSet a b) (hlen : xs.length + ys.length + zs.length ≤ n) :
    StronglyAssociates (leftAssocProd xs) (leftAssocProd ys) (leftAssocProd zs) := by
  have h1 := stronglyAssociates_one hstep.1 hstep.2.2.1 hstep.2.1
  by_cases hxe : xs = []; · subst hxe; exact ((h1 _ _).perm13).perm23
  by_cases hye : ys = []; · subst hye; exact (h1 _ _).perm23
  by_cases hze : zs = []; · subst hze; exact h1 _ _
  let rep (ws : List L) (s : Bool) : List L := if s then ws.reverse.map leftInv else ws
  have hrm {ws : List L} (hwm : ∀ x ∈ ws, x ∈ genSet a b) (s) : ∀ x ∈ rep ws s, x ∈ genSet a b :=
    fun x hx ↦ by cases s with | false => exact hwm x hx | true =>
      rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
      exact leftInv_mem_genSet hstep.1 (hwm w (List.mem_reverse.mp hw))
  have hs {as bs cs : List L} (hae : as ≠ []) (hbe : bs ≠ []) (hce : cs ≠ [])
      (ham : ∀ x ∈ as, x ∈ genSet a b) (hbm : ∀ x ∈ bs, x ∈ genSet a b)
      (hcm : ∀ x ∈ cs, x ∈ genSet a b) (hsum : as.length + bs.length + cs.length ≤ n) :
      SignedTripleAssociates (leftAssocProd as) (leftAssocProd bs) (leftAssocProd cs) := by
    have ha' := (leftInv_leftAssocProd_of_bounded hstep.1 hn a b hae (by omega) ham).symm
    have hb' := (leftInv_leftAssocProd_of_bounded hstep.1 hn a b hbe (by omega) hbm).symm
    have hc' := (leftInv_leftAssocProd_of_bounded hstep.1 hn a b hce (by omega) hcm).symm
    have hq (sa sb sc : Bool) : Associates
        [if sa then leftInv (leftAssocProd as) else leftAssocProd as,
         if sb then leftInv (leftAssocProd bs) else leftAssocProd bs,
         if sc then leftInv (leftAssocProd cs) else leftAssocProd cs] := by
      have h : Associates [leftAssocProd (rep as sa), leftAssocProd (rep bs sb),
          leftAssocProd (rep cs sc)] := by
        rw [associates_three_iff]; refine associates_three_leftAssocProd
          (by cases sa <;> simp [rep, hae]) (by cases sb <;> simp [rep, hbe])
          (by cases sc <;> simp [rep, hce])
          (hn.mono (by simp only [List.length_append]; cases sa <;> cases sb <;> cases sc <;>
            simp [rep] <;> omega) a b ((rep as sa ++ rep bs sb) ++ rep cs sc) rfl fun z hz ↦
            (List.mem_append.mp hz).elim
              (fun h ↦ (List.mem_append.mp h).elim (hrm ham sa z) (hrm hbm sb z)) (hrm hcm sc z))
      cases sa <;> cases sb <;> cases sc <;>
        simpa only [rep, ha', hb', hc', Bool.false_eq_true, ↓reduceIte] using h
    exact ⟨hq false false false, hq true false false, hq false true false, hq false false true,
      hq true true false, hq true false true, hq false true true, hq true true true⟩
  rw [stronglyAssociates_iff_twentyFour hstep.1 hstep.2.2.1 hstep.2.1]
  exact ⟨hs hxe hye hze hxs hys hzs hlen, hs hxe hze hye hxs hzs hys (by omega),
    hs hye hxe hze hys hxs hzs (by omega)⟩
private theorem stronglyAssociates_pair_leftAssocProd (hstep : IsSteppingUp L) (a b : L)
    {xs : List L} (hmem : ∀ x ∈ xs, x ∈ genSet a b) :
    StronglyAssociates a b (leftAssocProd xs) := by
  have hs := stronglyAssociates_self_right hstep.1 hstep.2.2.1 hstep.2.1
  induction xs using List.reverseRecOn with
  | nil => exact stronglyAssociates_one hstep.1 hstep.2.2.1 hstep.2.1 a b
  | append_singleton ys y ih =>
    have hy := hmem y (by simp); simp only [genSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    by_cases hys : ys = []
    · subst hys; rw [List.nil_append, leftAssocProd_singleton]
      rcases hy with hy | hy | hy | hy | hy <;> rw [hy]; exacts
        [stronglyAssociates_one hstep.1 hstep.2.2.1 hstep.2.1 a b, (hs b a).perm12,
          ((hs b a).inv_right hstep.1).perm12, hs a b, (hs a b).inv_right hstep.1]
    · have ih' := ih fun x hx ↦ hmem x (List.mem_append_left _ hx)
      rw [leftAssocProd_append_singleton hys y]; rcases hy with hy | hy | hy | hy | hy <;> rw [hy]
      exacts [by rwa [mul_one], (hstep.step_mul_left ih'.perm12).perm12,
        (hstep.step_mul_leftInv_right ih'.perm12).perm12, hstep.step_mul_left ih',
        hstep.step_mul_leftInv_right ih']
private theorem steppingUp_succ_step (hstep : IsSteppingUp L) {n : ℕ} (hn3 : ¬n < 3)
    (ih : HasBoundedDiassoc L n) (a b : L) (xs : List L) (hlen : xs.length = n + 1)
    (hmem : ∀ x ∈ xs, x ∈ genSet a b) :
    ∀ ℓ < n, leftAssocProd (xs.take (ℓ + 1)) * leftAssocProd (xs.drop (ℓ + 1)) =
      leftAssocProd (xs.take 1) * leftAssocProd (xs.drop 1) := by
  have hmd (k) : ∀ x ∈ xs.drop k, x ∈ genSet a b := fun _ hx ↦ hmem _ (List.mem_of_mem_drop hx)
  have hmt (k) : ∀ x ∈ xs.take k, x ∈ genSet a b := fun _ hx ↦ hmem _ (List.mem_of_mem_take hx)
  have hmdt (k m) : ∀ x ∈ (xs.drop k).take m, x ∈ genSet a b :=
    fun _ hx ↦ hmd k _ (List.mem_of_mem_take hx)
  have hmg (i) (hi : i < xs.length) : xs[i] ∈ genSet a b := hmem xs[i] (List.getElem_mem hi)
  have hmsa {u v w x : L} (hx : x ∈ ({u, leftInv u, v, leftInv v} : Set L)) :
      x ∈ ({u, v, w} : Set L) ∪ leftInv '' ({u, v, w} : Set L) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_image,
      exists_eq_or_imp, exists_eq_left] at hx ⊢; tauto
  have hne {zs : List L} (h : 1 ≤ zs.length) : zs ≠ [] := List.length_pos_iff.mp (by omega)
  have hth (k) (hk1 : 2 ≤ k) (hk2 : k ≤ n) :
      leftAssocProd (xs.take k) = xs[0] * leftAssocProd ((xs.drop 1).take (k - 1)) := by
    have hs : xs.take k = [xs[0]] ++ (xs.drop 1).take (k - 1) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      cases xs with | nil => simp at hlen | cons _ _ => rfl
    have ha := ih.mono hk2 a b (xs.take k) (by simp [hlen]; omega) (hmt k); rw [hs] at ha ⊢
    exact (ha.mul_eq (List.cons_ne_nil _ []) (hne (by simp [hlen]; omega))).symm
  have htl (k) (hk1 : 2 ≤ k) (hki : k - 1 < xs.length) :
      leftAssocProd (xs.take k) = leftAssocProd (xs.take (k - 1)) * xs[k - 1]'hki := by
    have ht := take_add_one_eq hki
    rw [show k - 1 + 1 = k from Nat.sub_add_cancel (Nat.le_of_succ_le hk1)] at ht
    conv_lhs => rw [ht]; exact leftAssocProd_append_singleton (hne (by simp [hlen]; omega)) _
  have hdh (k) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
      leftAssocProd (xs.drop k) = xs[k] * leftAssocProd (xs.drop (k + 1)) := by
    have ha := ih.mono (by simp [hlen]; omega) a b (xs.drop k) rfl (hmd k)
    rw [drop_eq_cons (by rw [hlen]; omega), ← List.singleton_append] at ha ⊢
    exact (ha.mul_eq (List.cons_ne_nil _ []) (hne (by simp [hlen]; omega))).symm
  have hdl (k) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
      leftAssocProd (xs.drop k) = leftAssocProd ((xs.drop k).take (n - k)) * xs[n] := by
    have ht := take_add_one_eq (xs := xs.drop k) (i := n - k) (by simp [hlen]; omega)
    rw [show n - k + 1 = (xs.drop k).length by simp [hlen]; omega, List.take_length,
      List.getElem_drop] at ht; simp only [show k + (n - k) = n by omega] at ht
    conv_lhs => rw [ht]; exact leftAssocProd_append_singleton (hne (by simp [hlen]; omega)) _
  let P : ℕ → L := fun ℓ ↦ leftAssocProd (xs.take (ℓ + 1)) * leftAssocProd (xs.drop (ℓ + 1))
  have ht1 : leftAssocProd (xs.take 1) = xs[0] := by
    simpa using congrArg leftAssocProd (take_add_one_eq (xs := xs) (i := 0) (by rw [hlen]; omega))
  have htwo (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length) (ws)
      (hws : ∀ x ∈ ws, x ∈ genSet a b) :
      StronglyAssociates xs[i] xs[j] (leftAssocProd ws) ∨ xs[i] = 1 ∨ xs[j] = 1 := by
    have hxi := hmg i hi; have hxj := hmg j hj
    simp only [genSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hxi hxj
    rcases hxi with h | h; · exact .inr (.inl h)
    rcases hxj with h' | h'; · exact .inr (.inr h')
    exact .inl (stronglyAssociates_of_mem_gen_two hstep.1
      (stronglyAssociates_pair_leftAssocProd hstep a b hws) h h')
  have hP01 : P 0 = P 1 := by
    have hi0 : 0 < xs.length := by rw [hlen]; omega
    have hi1 : 1 < xs.length := by rw [hlen]; omega
    have ht2 : xs.take 2 = [xs[0], xs[1]] := by rw [take_add_one_eq hi1, take_add_one_eq hi0]; rfl
    dsimp [P]; rw [ht1, ht2, leftAssocProd_cons_cons, leftAssocProd_singleton,
      hdh 1 (by omega) (by omega)]
    rcases htwo 0 1 hi0 hi1 (xs.drop 2) (hmd 2) with h | h | h
    exacts [h.assoc.symm, by simp [h], by simp [h]]
  have hPn : P (n - 2) = P (n - 1) := by
    have hin1 : n - 1 < xs.length := by rw [hlen]; omega
    have hin : n < xs.length := by rw [hlen]; omega
    have hnil : xs.drop (n + 1) = [] := by rw [← hlen, List.drop_length]
    dsimp [P]; rw [show n - 2 + 1 = n - 1 by omega, show n - 1 + 1 = n by omega,
      htl n (by omega) hin1, drop_eq_cons hin1, show n - 1 + 1 = n by omega, drop_eq_cons hin,
      hnil, leftAssocProd_cons_cons, leftAssocProd_singleton, leftAssocProd_singleton]
    rcases htwo (n - 1) n hin1 hin (xs.take (n - 1)) (hmt (n - 1)) with h | h | h
    exacts [(h.perm13.perm23).assoc.symm, by simp [h], by simp [h]]
  intro ℓ; induction ℓ using Nat.strong_induction_on with | ind ℓ ih_ell =>
    intro hℓn; if hℓ0 : ℓ = 0 then subst hℓ0; rfl
    else if hℓ1 : ℓ = 1 then subst hℓ1; exact hP01.symm
    else if hℓ_last : ℓ = n - 1 then
      subst hℓ_last; exact hPn.symm.trans (ih_ell (n - 2) (by omega) (by omega)) else
      have hℓ_ub : ℓ ≤ n - 2 := by omega
      have hℓ_lt : ℓ < xs.length := by rw [hlen]; omega
      suffices hstep_eq : P ℓ = P (ℓ - 1) ∨ P ℓ = P 0 by
        rcases hstep_eq with h1 | h2; exacts [h1.trans (ih_ell (ℓ - 1) (by omega) (by omega)), h2]
      let A := leftAssocProd (xs.take ℓ); let B := leftAssocProd (xs.drop (ℓ + 1)); let xℓ := xs[ℓ]
      have hPℓ_eq : P ℓ = (A * xℓ) * B := by simp only [P, A, B, xℓ]; rw [take_add_one_eq hℓ_lt,
        leftAssocProd_append_singleton (hne (by simp [hlen]; omega))]
      have hPℓ1_eq : P (ℓ - 1) = A * (xℓ * B) := by
        simp only [P, A, B, xℓ]; rw [show ℓ - 1 + 1 = ℓ by omega, hdh ℓ (by omega) (by omega)]
      if hxℓ1 : xℓ = 1 then left; rw [hPℓ_eq, hPℓ1_eq, hxℓ1, mul_one, one_mul] else
      have hAB {As Bs : List L} (hAsm : ∀ x ∈ As, x ∈ genSet a b) (hBsm : ∀ x ∈ Bs, x ∈ genSet a b)
          (hA : leftAssocProd As = A) (hB : leftAssocProd Bs = B)
          (hAs : 1 ≤ As.length := by simp [hlen]; omega)
          (hBs : 1 ≤ Bs.length := by simp [hlen]; omega)
          (hl : As.length + Bs.length + 1 ≤ n := by simp [hlen]; omega) : P ℓ = P (ℓ - 1) := by
        rw [hPℓ_eq, hPℓ1_eq, ← hA, ← hB]; exact associates_three_leftAssocProd (hne hAs)
          (List.cons_ne_nil xℓ []) (hne hBs) (ih.mono hl a b ((As ++ [xℓ]) ++ Bs) (by simp; omega)
            fun z hz ↦ (List.mem_append.mp hz).elim (fun h ↦ (List.mem_append.mp h).elim (hAsm z)
              (fun h' ↦ List.mem_singleton.mp h' ▸ hmg ℓ hℓ_lt)) (hBsm z))
      if hx0_1 : xs[0] = 1 then exact .inl (hAB (hmdt 1 (ℓ - 1)) (hmd (ℓ + 1))
        (by dsimp [A]; rw [hth ℓ (by omega) (by omega), hx0_1, one_mul]) rfl)
      else if hxℓm_1 : xs[ℓ - 1] = 1 then exact .inl (hAB (hmt (ℓ - 1)) (hmd (ℓ + 1))
        (by dsimp [A]; rw [htl ℓ (by omega) (by rw [hlen]; omega), hxℓm_1, mul_one]) rfl)
      else if hxℓp_1 : xs[ℓ + 1] = 1 then exact .inl (hAB (hmt ℓ) (hmd (ℓ + 2)) rfl
        (by dsimp [B]; rw [hdh (ℓ + 1) (by omega) (by omega), hxℓp_1, one_mul]))
      else if hxn_1 : xs[n] = 1 then exact .inl (hAB (hmt ℓ) (hmdt (ℓ + 1) (n - ℓ - 1)) rfl
        (by dsimp [B]; rw [hdl (ℓ + 1) (by omega) (by omega),
          show n - (ℓ + 1) = n - ℓ - 1 by omega, hxn_1, mul_one])) else
      have hstep_cd (c d : L) (hcm : c ∈ genSet a b) (hdm : d ∈ genSet a b)
          (hxℓ_c : xℓ = c ∨ xℓ = leftInv c)
          (hcl : ∀ z ∈ genSet a b, z ≠ 1 → (z = c ∨ z = leftInv c) ∨ (z = d ∨ z = leftInv d)) :
          P ℓ = P (ℓ - 1) ∨ P ℓ = P 0 := by
        have hUV {U V : List L} (hU : ∀ z ∈ U, z ∈ genSet a b) (hV : ∀ z ∈ V, z ∈ genSet a b)
            (f : StronglyAssociates (leftAssocProd U) c (leftAssocProd V) →
              StronglyAssociates A c B)
            (hUVl : U.length + V.length + 1 ≤ n := by simp [hlen]; omega) : P ℓ = P (ℓ - 1) := by
          have hb := stronglyAssociates_of_hasBoundedDiassoc hstep ih a b U [c] V
            hU (fun _ hz ↦ (List.mem_singleton.mp hz) ▸ hcm) hV (by simp; omega)
          rw [leftAssocProd_singleton] at hb; rw [hPℓ_eq, hPℓ1_eq]
          exact f hb A xℓ B (.inl (by simp [A])) (hmsa (by simp [hxℓ_c])) (.inl (by simp [B]))
        rcases hcl xs[0] (hmg 0 (by omega)) hx0_1 with h0 | hx0_d
        · refine .inl (hUV (hmdt 1 (ℓ - 1)) (hmd (ℓ + 1)) fun hb ↦ ?_); dsimp [A, B]
          rw [hth ℓ (by omega) (by omega)]; rcases h0 with h | h <;> rw [h]
          exacts [(hstep.step_mid_mul_left hb.perm12).perm12,
            (hstep.step_mid_leftInv_mul hb.perm12).perm12]
        rcases hcl xs[ℓ - 1] (hmg (ℓ - 1) (by omega)) hxℓm_1 with hm | _
        · refine .inl (hUV (hmt (ℓ - 1)) (hmd (ℓ + 1)) fun hb ↦ ?_); dsimp [A, B]
          rw [htl ℓ (by omega) (by rw [hlen]; omega)]; rcases hm with h | h <;> rw [h]
          exacts [(hstep.step_mul_left hb.perm13).perm13,
            (hstep.step_mul_leftInv_right hb.perm13).perm13]
        rcases hcl xs[ℓ + 1] (hmg (ℓ + 1) (by omega)) hxℓp_1 with hp | hxℓp_d
        · refine .inl (hUV (hmt ℓ) (hmd (ℓ + 2)) fun hb ↦ ?_); dsimp [A, B]
          rw [hdh (ℓ + 1) (by omega) (by omega)]; rcases hp with h | h <;> rw [h]
          exacts [hstep.step_mul_right hb, hstep.step_leftInv_mul_right hb]
        rcases hcl xs[n] (hmg n (by omega)) hxn_1 with hnc | _
        · refine .inl (hUV (hmt ℓ) (hmdt (ℓ + 1) (n - ℓ - 1)) fun hb ↦ ?_); dsimp [A, B]
          rw [hdl (ℓ + 1) (by omega) (by omega), show n - (ℓ + 1) = n - ℓ - 1 by omega]
          rcases hnc with h | h <;> rw [h]
          exacts [hstep.step_mul_left hb, hstep.step_mul_leftInv_right hb]
        right; let M := (xs.drop 1).take ℓ
        have hs : xs.drop 1 = M ++ xs.drop (ℓ + 1) := by
          simpa [M, List.drop_drop] using (List.take_append_drop ℓ (xs.drop 1)).symm
        have ha := (hs ▸ ih a b (xs.drop 1) (by simp [hlen]) (hmd 1)).mul_eq
          (hne (by simp [M, hlen]; omega)) (hne (by simp [hlen]; omega))
        have hbase := stronglyAssociates_of_hasBoundedDiassoc hstep ih a b [d] M (xs.drop (ℓ + 2))
          (fun _ hz ↦ (List.mem_singleton.mp hz) ▸ hdm) (hmdt 1 ℓ) (hmd (ℓ + 2))
          (by simp [M, hlen]; omega)
        rw [leftAssocProd_singleton] at hbase
        have hstepB : StronglyAssociates d (leftAssocProd M) B := by
          dsimp [B]; rw [hdh (ℓ + 1) (by omega) (by omega)]; rcases hxℓp_d with h | h <;> rw [h]
          exacts [(hstep.step_mul_right hbase.perm12).perm12,
            (hstep.step_leftInv_mul_right hbase.perm12).perm12]
        have hd1 : leftAssocProd (xs.drop 1) = leftAssocProd M * B := by dsimp [B]; rw [hs, ← ha]
        simp only [P, zero_add, ht1, hd1]
        rw [hth (ℓ + 1) (by omega) (by omega), show ℓ + 1 - 1 = ℓ by omega]
        exact hstepB xs[0] (leftAssocProd M) B (hmsa (u := d) (v := leftAssocProd M) (w := B)
          (by rcases hx0_d with h | h <;> simp [h])) (.inl (by simp)) (.inl (by simp))
      have hxℓ_mem := hmg ℓ hℓ_lt; have hg : a ∈ genSet a b ∧ b ∈ genSet a b := by simp [genSet]
      simp only [genSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hxℓ_mem
      have hcd : ∀ z ∈ genSet a b, z ≠ 1 → (z = a ∨ z = leftInv a) ∨ (z = b ∨ z = leftInv b) :=
        fun z hz _ ↦ by simp only [genSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hz; tauto
      rcases hxℓ_mem with h1 | ha | hia | hb | hib; exacts [absurd h1 hxℓ1,
        hstep_cd a b hg.1 hg.2 (.inl ha) hcd, hstep_cd a b hg.1 hg.2 (.inr hia) hcd,
        hstep_cd b a hg.2 hg.1 (.inl hb) fun z hz h ↦ (hcd z hz h).symm,
        hstep_cd b a hg.2 hg.1 (.inr hib) fun z hz h ↦ (hcd z hz h).symm]
private theorem steppingUp_hasBoundedDiassoc (hstep : IsSteppingUp L) (n : ℕ) :
    HasBoundedDiassoc L n := by
  induction n with
  | zero => exact fun a b xs hl _ _ _ hu _ ↦
      absurd (List.length_eq_zero_iff.mp hl) (isAssocProd_ne_nil hu)
  | succ n ih =>
    by_cases hn3 : n < 3
    · exact ((hasBoundedDiassoc_three_iff hstep.1).mpr ⟨hstep.2.2.1, hstep.2.1⟩).mono (by omega)
    intro a b xs hlen hmem; have hP := steppingUp_succ_step hstep hn3 ih a b xs hlen hmem
    refine fun u v hu hv ↦ ?_; suffices hc : ∀ w, IsAssocProd xs w →
      w = leftAssocProd (xs.take 1) * leftAssocProd (xs.drop 1) from (hc u hu).trans (hc v hv).symm
    intro w hw
    rcases (isAssocProd_split_iff (by omega)).mp hw with ⟨i, hi1, hil, a', b', ha', hb', rfl⟩
    obtain ⟨ℓ, rfl⟩ : ∃ ℓ, i = ℓ + 1 := ⟨i - 1, by omega⟩
    rw [(ih.mono (by simp [hlen]; omega) a b _ rfl fun x hx ↦
      hmem x (List.mem_of_mem_take hx)).eq_leftAssocProd ha', (ih.mono (by simp [hlen]) a b _ rfl
      fun x hx ↦ hmem x (List.mem_of_mem_drop hx)).eq_leftAssocProd hb']
    exact hP ℓ (by omega)
/-- Every stepping-up loop is diassociative (Lemma 6.6). -/
theorem IsSteppingUp.isDiassociative (h : IsSteppingUp L) : IsDiassociative L :=
  (isDiassociative_iff_forall_hasBoundedDiassoc h.1).mpr (steppingUp_hasBoundedDiassoc h)
end SteppingUpDef
end Papers.arxiv_2312_06061
