module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerem Geva, Matthew J. Katz, Joseph S. B.
   Mitchell, Eli Packer, "Minimum-link $C$-Oriented Paths Visiting a Sequence of Regions in the
   Plane", arXiv:2302.06776, https://arxiv.org/abs/2302.06776. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06776.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Path Surgery Operations for $C$-Oriented Polygonal Paths

This module provides path surgery operations on `COrientedPath C`: multi-link appending
`appendLinks`, concatenation `concat`, prefix/suffix splitting `takePos`/`dropPos`,
zero-length link removal `simplify`, and single-link segment steps `segStepPath`, together with
position-lifting lemmas preserving visitation order.

## Main definitions

* `COrientedPath.appendLinks`, `COrientedPath.concat`: Appending and concatenating paths.
* `COrientedPath.takePos`, `COrientedPath.dropPos`: Splitting a path at a position.
* `COrientedPath.simplify`: Removing zero-length links and merging collinear links
  (`main.tex:199`).
* `segStepPath`: Single-link $C$-oriented path between two points on a $C$-oriented segment.
-/

public section

namespace Papers.arxiv_2302_06776

namespace COrientedPath

variable {C : OrientationSet}

/-- Transport a `PathPos` across an equality of paths. -/
private def castPathPos {π₁ π₂ : COrientedPath C} (h : π₁ = π₂) (p : PathPos π₁) :
    PathPos π₂ := h ▸ p

private theorem castPathPos_idx {π₁ π₂ : COrientedPath C} (h : π₁ = π₂) (p : PathPos π₁) :
    (castPathPos h p).idx = p.idx := by subst h; rfl

private theorem castPathPos_param {π₁ π₂ : COrientedPath C} (h : π₁ = π₂) (p : PathPos π₁) :
    (castPathPos h p).param = p.param := by subst h; rfl

private theorem castPathPos_evalPos {π₁ π₂ : COrientedPath C} (h : π₁ = π₂) (p : PathPos π₁) :
    π₂.evalPos (castPathPos h p) = π₁.evalPos p := by subst h; rfl

private theorem castPathPos_le {π₁ π₂ : COrientedPath C} (h : π₁ = π₂)
    (p₁ p₂ : PathPos π₁) (hle : PathPos.le p₁ p₂) :
    PathPos.le (castPathPos h p₁) (castPathPos h p₂) := by subst h; exact hle

/-- Fold `pushLink` over a list of links. -/
public noncomputable def appendLinks (π : COrientedPath C) : List (Link C) → COrientedPath C
  | [] => π
  | l :: ls => (π.pushLink l).appendLinks ls

@[simp]
public theorem appendLinks_nil (π : COrientedPath C) : π.appendLinks [] = π := by
  unfold appendLinks; rfl

@[simp]
public theorem appendLinks_cons (π : COrientedPath C) (l : Link C) (ls : List (Link C)) :
    π.appendLinks (l :: ls) = (π.pushLink l).appendLinks ls := by
  conv_lhs => unfold appendLinks

/-- `appendLinks` distributes over list append. -/
public theorem appendLinks_append (π : COrientedPath C) (ls₁ ls₂ : List (Link C)) :
    π.appendLinks (ls₁ ++ ls₂) = (π.appendLinks ls₁).appendLinks ls₂ := by
  induction ls₁ generalizing π with
  | nil => simp
  | cons l ls ih => rw [List.cons_append, appendLinks_cons, appendLinks_cons, ih]

/-- `appendLinks` preserves the starting point. -/
public theorem appendLinks_start (π : COrientedPath C) (ls : List (Link C)) :
    (π.appendLinks ls).start = π.start := by
  induction ls generalizing π with
  | nil => simp
  | cons l ls ih => rw [appendLinks_cons, ih, pushLink_start]

/-- `appendLinks` adds `linksDisplacement ls` to the endpoint. -/
public theorem appendLinks_endpoint (π : COrientedPath C) (ls : List (Link C)) :
    (π.appendLinks ls).endpoint = π.endpoint + linksDisplacement ls := by
  induction ls generalizing π with
  | nil => simp
  | cons l ls ih =>
    rw [appendLinks_cons, ih, pushLink_endpoint, linksDisplacement_cons, add_assoc]

/-- `appendLinks` increases length by at most `ls.length`. -/
public theorem appendLinks_length_le (π : COrientedPath C) (ls : List (Link C)) :
    (π.appendLinks ls).length ≤ π.length + ls.length := by
  induction ls generalizing π with
  | nil => simp
  | cons l ls ih =>
    rw [appendLinks_cons]
    have h1 := ih (π.pushLink l)
    have h2 := π.pushLink_length_le l
    simp only [List.length_cons]
    omega

/-- `appendLinks` never decreases length. -/
public theorem length_le_appendLinks (π : COrientedPath C) (ls : List (Link C)) :
    π.length ≤ (π.appendLinks ls).length := by
  induction ls generalizing π with
  | nil => exact le_rfl
  | cons l ls ih =>
    rw [appendLinks_cons]
    exact _root_.le_trans (π.length_le_pushLink l) (ih (π.pushLink l))

/-- Lift a position across `appendLinks`, keeping exact `idx`, `param`, and `evalPos`. -/
public theorem exists_liftPos_appendLinks (π : COrientedPath C) (ls : List (Link C))
    (p : PathPos π) :
    ∃ p' : PathPos (π.appendLinks ls),
      p'.idx = p.idx ∧ p'.param = p.param ∧ (π.appendLinks ls).evalPos p' = π.evalPos p := by
  induction ls generalizing π with
  | nil => exact ⟨p, rfl, rfl, rfl⟩
  | cons l ls ih =>
    obtain ⟨p₁, h1, h2, h3⟩ := π.exists_liftPos_pushLink l p
    obtain ⟨p₂, h4, h5, h6⟩ := ih (π.pushLink l) p₁
    have hcons : (π.pushLink l).appendLinks ls = π.appendLinks (l :: ls) :=
      (π.appendLinks_cons l ls).symm
    exact ⟨castPathPos hcons p₂, (castPathPos_idx hcons p₂).trans (h4.trans h1),
      (castPathPos_param hcons p₂).trans (h5.trans h2),
      (castPathPos_evalPos hcons p₂).trans (h6.trans h3)⟩

/-- Structural lemma: appending a valid `adj_ne` link list whose head differs from `lastDir`
simply concatenates the link lists. -/
private theorem appendLinks_links_of_ne (P : COrientedPath C) (ls : List (Link C))
    (hadj : ∀ i : ℕ, (h : i + 1 < ls.length) → (ls[i]'(by omega)).dir ≠ (ls[i + 1]'h).dir)
    (hne : ∀ (hP : P.links ≠ []) (hl : ls ≠ []), (P.links.getLast hP).dir ≠ (ls.head hl).dir) :
    (P.appendLinks ls).links = P.links ++ ls := by
  induction ls generalizing P with
  | nil => simp
  | cons hd tl ih =>
    rw [appendLinks_cons]
    have hpush_eq : (P.pushLink hd).links = P.links ++ [hd] := by
      by_cases hP : P.links = []
      · rw [P.pushLink_links_of_nil hd hP, hP, List.nil_append]
      · exact P.pushLink_links_of_ne hd hP (hne hP (List.cons_ne_nil hd tl))
    have htl_adj : ∀ i : ℕ, (h : i + 1 < tl.length) →
        (tl[i]'(by omega)).dir ≠ (tl[i + 1]'h).dir := fun i hi ↦ hadj (i + 1) (by simp; omega)
    have hne_tl : ∀ (hP' : (P.pushLink hd).links ≠ []) (htl : tl ≠ []),
        ((P.pushLink hd).links.getLast hP').dir ≠ (tl.head htl).dir := by
      intro hP' htl
      have hld := P.pushLink_lastDir hd
      rw [lastDir_eq_getLast] at hld
      rw [hld]
      cases tl with
      | nil => exact absurd rfl htl
      | cons hd2 tl2 => simpa using hadj 0 (by simp)
    rw [ih (P.pushLink hd) htl_adj hne_tl, hpush_eq, List.append_assoc, List.singleton_append]

/-- Concatenate two `C`-oriented paths `π₁` and `π₂` (assuming `π₂.start = π₁.endpoint`). -/
public noncomputable def concat (π₁ π₂ : COrientedPath C) : COrientedPath C :=
  π₁.appendLinks π₂.links

/-- `concat` equals `appendLinks` on the link list of the second path. -/
public theorem concat_eq_appendLinks (π₁ π₂ : COrientedPath C) :
    π₁.concat π₂ = π₁.appendLinks π₂.links := by rfl

/-- Starting point of `concat`. -/
public theorem concat_start (π₁ π₂ : COrientedPath C) : (π₁.concat π₂).start = π₁.start :=
  π₁.appendLinks_start π₂.links

/-- Endpoint of `concat` when `π₂.start = π₁.endpoint`. -/
public theorem concat_endpoint (π₁ π₂ : COrientedPath C) (h : π₂.start = π₁.endpoint) :
    (π₁.concat π₂).endpoint = π₂.endpoint := by
  unfold concat
  rw [π₁.appendLinks_endpoint, ← h, ← endpoint_eq_add_displacement]

/-- Length bound for `concat`: `(π₁.concat π₂).length ≤ π₁.length + π₂.length`. -/
public theorem concat_length_le (π₁ π₂ : COrientedPath C) :
    (π₁.concat π₂).length ≤ π₁.length + π₂.length :=
  π₁.appendLinks_length_le π₂.links

/-- If `π₁` and `π₂` share the orientation at the junction, `concat` merges the two boundary links,
saving one link: `(π₁.concat π₂).length = π₁.length + π₂.length - 1`. -/
public theorem concat_length_of_same_dir (π₁ π₂ : COrientedPath C)
    (h₁ : π₁.links ≠ []) (h₂ : π₂.links ≠ [])
    (hdir : (π₁.links.getLast h₁).dir = (π₂.links.head h₂).dir) :
    (π₁.concat π₂).length = π₁.length + π₂.length - 1 := by
  cases hls₂ : π₂.links with
  | nil => exact absurd hls₂ h₂
  | cons hd tl =>
    have hdir' : π₁.lastDir h₁ = hd.dir := by
      rw [lastDir_eq_getLast]; simpa [hls₂] using hdir
    have hadj₂ : ∀ i : ℕ, (h : i + 1 < (hd :: tl).length) →
        ((hd :: tl)[i]'(by omega)).dir ≠ ((hd :: tl)[i + 1]'h).dir := by
      intro i hi
      have h1 := π₂.adj_ne i (by rw [hls₂]; exact hi)
      simp only [hls₂] at h1; exact h1
    have htl_adj : ∀ i : ℕ, (h : i + 1 < tl.length) →
        (tl[i]'(by omega)).dir ≠ (tl[i + 1]'h).dir := fun i hi ↦ hadj₂ (i + 1) (by simp; omega)
    have hne_tl : ∀ (hP' : (π₁.pushLink hd).links ≠ []) (htl : tl ≠ []),
        ((π₁.pushLink hd).links.getLast hP').dir ≠ (tl.head htl).dir := by
      intro hP' htl
      have hld := π₁.pushLink_lastDir hd
      rw [lastDir_eq_getLast] at hld
      rw [hld]
      cases tl with
      | nil => exact absurd rfl htl
      | cons hd2 tl2 => simpa using hadj₂ 0 (by simp)
    unfold concat length
    rw [hls₂, appendLinks_cons, appendLinks_links_of_ne (π₁.pushLink hd) tl htl_adj hne_tl,
      List.length_append]
    have hpl : (π₁.pushLink hd).links.length = π₁.links.length :=
      π₁.pushLink_length_of_eq hd h₁ hdir'
    rw [hpl]
    simp only [List.length_cons]
    omega

/-- Lift a position `p` on `π₁` into `π₁.concat π₂` keeping exact `idx`, `param`, and
`evalPos`. -/
public theorem exists_liftPos_concat_left (π₁ π₂ : COrientedPath C) (p : PathPos π₁) :
    ∃ p' : PathPos (π₁.concat π₂),
      p'.idx = p.idx ∧ p'.param = p.param ∧ (π₁.concat π₂).evalPos p' = π₁.evalPos p :=
  π₁.exists_liftPos_appendLinks π₂.links p

/-- Lift a position `q` on `π₂` to a position `q'` on `π₁.concat π₂` preserving `evalPos`,
bounding `(lift q).idx ≤ π₁.links.length + q.idx`, and dominating all lifted positions of `π₁`. -/
public theorem exists_liftPos_concat_right (π₁ π₂ : COrientedPath C)
    (hjoin : π₂.start = π₁.endpoint) :
    ∃ lift : PathPos π₂ → PathPos (π₁.concat π₂),
      (∀ q₁ q₂ : PathPos π₂, PathPos.le q₁ q₂ → PathPos.le (lift q₁) (lift q₂)) ∧
      (∀ (p : PathPos π₁) (p' : PathPos (π₁.concat π₂)),
        p'.idx = p.idx → p'.param = p.param → ∀ q : PathPos π₂, PathPos.le p' (lift q)) ∧
      (∀ q : PathPos π₂, (lift q).idx ≤ π₁.links.length + q.idx) ∧
      ∀ q : PathPos π₂, (π₁.concat π₂).evalPos (lift q) = π₂.evalPos q := by
  cases hls₂ : π₂.links with
  | nil =>
    have hceq : π₁.concat π₂ = π₁ := by simp [concat, hls₂]
    let lift : PathPos π₂ → PathPos (π₁.concat π₂) := fun _ ↦ (π₁.concat π₂).endPos
    refine ⟨lift, fun _ _ _ ↦ PathPos.le_refl _, fun _ p' _ _ _ ↦ PathPos.le_endPos p',
      fun q ↦ ?_, fun q ↦ ?_⟩
    · simp only [lift]
      have hlen : (π₁.concat π₂).links.length = π₁.links.length :=
        congrArg (fun p ↦ p.links.length) hceq
      exact _root_.le_trans (π₁.concat π₂).endPos_idx_le (by rw [hlen]; exact Nat.le_add_right _ _)
    · simp only [lift, evalPos_endPos]
      rw [hceq]
      have hnot : ¬ q.idx < π₂.links.length := by simp [hls₂]
      rw [evalPos_of_not_lt q hnot, hjoin]
  | cons hd tl =>
    have hadj₂ : ∀ i : ℕ, (h : i + 1 < (hd :: tl).length) →
        ((hd :: tl)[i]'(by omega)).dir ≠ ((hd :: tl)[i + 1]'h).dir := by
      intro i hi
      have h1 := π₂.adj_ne i (by rw [hls₂]; exact hi)
      simp only [hls₂] at h1; exact h1
    have htl_adj : ∀ i : ℕ, (h : i + 1 < tl.length) →
        (tl[i]'(by omega)).dir ≠ (tl[i + 1]'h).dir := fun i hi ↦ hadj₂ (i + 1) (by simp; omega)
    have hne_tl : ∀ (hP' : (π₁.pushLink hd).links ≠ []) (htl : tl ≠ []),
        ((π₁.pushLink hd).links.getLast hP').dir ≠ (tl.head htl).dir := by
      intro hP' htl
      have hld := π₁.pushLink_lastDir hd
      rw [lastDir_eq_getLast] at hld
      rw [hld]
      cases tl with
      | nil => exact absurd rfl htl
      | cons hd2 tl2 => simpa using hadj₂ 0 (by simp)
    by_cases h1ne : π₁.links ≠ []
    · by_cases hdir : (π₁.links.getLast h1ne).dir = hd.dir
      · let merged : Link C :=
          ⟨(π₁.links.getLast h1ne).dir, (π₁.links.getLast h1ne).len + hd.len,
            (π₁.links.getLast h1ne).dir_mem,
            add_nonneg (π₁.links.getLast h1ne).len_nonneg hd.len_nonneg⟩
        have hlinks : (π₁.concat π₂).links = π₁.links.dropLast ++ [merged] ++ tl := by
          unfold concat
          rw [hls₂, appendLinks_cons, appendLinks_links_of_ne (π₁.pushLink hd) tl htl_adj hne_tl,
            π₁.pushLink_links_of_eq hd h1ne hdir]
        have hlen_c : (π₁.concat π₂).links.length = π₁.links.length - 1 + π₂.links.length := by
          rw [hlinks, hls₂]
          simp only [List.length_append, List.length_dropLast, List.length_cons, List.length_nil]
          omega
        have hpos1 : 0 < π₁.links.length := List.length_pos_of_ne_nil h1ne
        have hidx_lt : ∀ q : PathPos π₂,
            π₁.links.length - 1 + q.idx < (π₁.concat π₂).links.length := by
          intro q
          rcases q.idx_bound with hq | ⟨hq0, _⟩
          · rw [hlen_c]; change q.idx < π₂.links.length at hq; omega
          · change π₂.links.length = 0 at hq0; simp [hls₂] at hq0
        let lift : PathPos π₂ → PathPos (π₁.concat π₂) := fun q ↦ {
          idx := π₁.links.length - 1 + q.idx
          param := if q.idx = 0 then (π₁.links.getLast h1ne).len + q.param else q.param
          idx_bound := Or.inl (hidx_lt q)
          param_nonneg := by
            split_ifs
            · exact add_nonneg (π₁.links.getLast h1ne).len_nonneg q.param_nonneg
            · exact q.param_nonneg
          param_le := fun h' ↦ by
            have hqlt : q.idx < π₂.links.length := by
              rcases q.idx_bound with hq | ⟨hq0, _⟩
              · exact hq
              · change π₂.links.length = 0 at hq0; simp [hls₂] at hq0
            have hqle := q.param_le hqlt
            have hlen_dl : π₁.links.dropLast.length = π₁.links.length - 1 := List.length_dropLast
            split_ifs with hq0
            · have hget_c : (π₁.concat π₂).links[π₁.links.length - 1 + q.idx]'h' = merged := by
                have h1 : (π₁.concat π₂).links[π₁.links.length - 1 + q.idx]'h' =
                    (π₁.links.dropLast ++ [merged] ++ tl)[π₁.links.length - 1 + q.idx]'(by
                      rw [← hlinks]; exact h') := by simp only [hlinks]
                rw [h1, List.getElem_append_left (by simp [hlen_dl, hq0]),
                  List.getElem_append_right (by rw [hlen_dl]; omega)]
                have hsub : π₁.links.length - 1 + q.idx - π₁.links.dropLast.length = 0 := by
                  rw [hlen_dl]; omega
                simp only [hsub, List.getElem_singleton]
              rw [hget_c]
              have hget_2 : π₂.links[q.idx]'hqlt = hd := by simp [hls₂, hq0]
              rw [hget_2] at hqle
              simp only [merged]; linarith
            · have hget_c : (π₁.concat π₂).links[π₁.links.length - 1 + q.idx]'h' =
                  π₂.links[q.idx]'hqlt := by
                have h1 : (π₁.concat π₂).links[π₁.links.length - 1 + q.idx]'h' =
                    (π₁.links.dropLast ++ [merged] ++ tl)[π₁.links.length - 1 + q.idx]'(by
                      rw [← hlinks]; exact h') := by simp only [hlinks]
                rw [h1, List.getElem_append_right (by simp [hlen_dl]; omega)]
                have hsub : π₁.links.length - 1 + q.idx - (π₁.links.dropLast ++ [merged]).length =
                    q.idx - 1 := by simp [hlen_dl]; omega
                simp only [hsub]
                have hq2 : (π₂.links[q.idx]'hqlt) = tl[q.idx - 1]'(by
                    simp [hls₂] at hqlt; omega) := by
                  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hq0
                  simp only [hls₂, hr, List.getElem_cons_succ, Nat.succ_sub_one]
                exact hq2.symm
              rw [hget_c]; exact hqle
          param_zero_of_empty := fun h0 ↦ by
            have := hidx_lt q; change (π₁.concat π₂).links.length = 0 at h0; omega }
        refine ⟨lift, ?_, ?_, fun q ↦ by simp only [lift]; omega, ?_⟩
        · intro q₁ q₂ hle
          rw [PathPos.le_iff] at hle ⊢
          simp only [lift]
          rcases hle with hlt | ⟨heq, hple⟩
          · left; omega
          · right; refine ⟨by omega, ?_⟩
            rw [heq]; split_ifs <;> linarith
        · intro p p' hpi hpp q
          rw [PathPos.le_iff]
          simp only [lift]
          rcases p.idx_bound with hplt | ⟨hp0, _⟩
          · change p.idx < π₁.links.length at hplt
            by_cases hq0 : q.idx = 0
            · rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hplt) with hpeq | hplt'
              · right; refine ⟨by omega, ?_⟩
                rw [hpp]; simp only [hq0, ↓reduceIte]
                have hple := p.param_le hplt
                have hget : π₁.links[p.idx]'hplt = π₁.links.getLast h1ne := by
                  rw [List.getLast_eq_getElem]; congr 1
                rw [hget] at hple
                linarith [q.param_nonneg]
              · left; omega
            · left; omega
          · exact absurd (List.eq_nil_of_length_eq_zero hp0) h1ne
        · intro q
          have hqlt : q.idx < π₂.links.length := by
            rcases q.idx_bound with hq | ⟨hq0, _⟩
            · exact hq
            · change π₂.links.length = 0 at hq0; simp [hls₂] at hq0
          have hlen_dl : π₁.links.dropLast.length = π₁.links.length - 1 := List.length_dropLast
          have hlt_c := hidx_lt q
          rw [evalPos_of_lt (lift q) hlt_c, evalPos_of_lt q hqlt,
            vertex_eq_add_take, vertex_eq_add_take, concat_start]
          dsimp only [lift]
          split_ifs with hq0
          · have htake_c : (π₁.concat π₂).links.take (π₁.links.length - 1 + q.idx) =
                π₁.links.dropLast := by
              rw [hlinks, hq0, add_zero, List.append_assoc,
                List.take_append_of_le_length (by rw [hlen_dl]),
                List.take_of_length_le (by rw [hlen_dl])]
            have hget_c : (π₁.concat π₂).links[π₁.links.length - 1 + q.idx]'hlt_c = merged := by
              have h1 : (π₁.concat π₂).links[π₁.links.length - 1 + q.idx]'hlt_c =
                  (π₁.links.dropLast ++ [merged] ++ tl)[π₁.links.length - 1 + q.idx]'(by
                    rw [← hlinks]; exact hlt_c) := by simp only [hlinks]
              rw [h1, List.getElem_append_left (by simp [hlen_dl, hq0]),
                List.getElem_append_right (by rw [hlen_dl]; omega)]
              have hsub : π₁.links.length - 1 + q.idx - π₁.links.dropLast.length = 0 := by
                rw [hlen_dl]; omega
              simp only [hsub, List.getElem_singleton]
            have hget_2 : (π₂.links[q.idx]'hqlt).dir = hd.dir := by simp [hls₂, hq0]
            rw [htake_c, hget_c, hget_2, hq0, List.take_zero, linksDisplacement_nil, add_zero,
              hjoin, endpoint_eq_add_displacement]
            simp only [merged, hdir, add_smul]
            have hsplit : π₁.links = π₁.links.dropLast ++ [π₁.links.getLast h1ne] :=
              (List.dropLast_append_getLast h1ne).symm
            conv_rhs => rw [hsplit]
            simp only [linksDisplacement_append, linksDisplacement_cons, linksDisplacement_nil,
              add_zero, hdir, add_assoc]
          · have htake_c : (π₁.concat π₂).links.take (π₁.links.length - 1 + q.idx) =
                π₁.links.dropLast ++ [merged] ++ tl.take (q.idx - 1) := by
              rw [hlinks, List.take_append]
              have h1 : (π₁.links.dropLast ++ [merged]).length ≤ π₁.links.length - 1 + q.idx := by
                simp [hlen_dl]; omega
              rw [List.take_of_length_le h1]
              have hsub : π₁.links.length - 1 + q.idx - (π₁.links.dropLast ++ [merged]).length =
                  q.idx - 1 := by simp [hlen_dl]; omega
              rw [hsub]
            have hget_c : (π₁.concat π₂).links[π₁.links.length - 1 + q.idx]'hlt_c =
                π₂.links[q.idx]'hqlt := by
              have h1 : (π₁.concat π₂).links[π₁.links.length - 1 + q.idx]'hlt_c =
                  (π₁.links.dropLast ++ [merged] ++ tl)[π₁.links.length - 1 + q.idx]'(by
                    rw [← hlinks]; exact hlt_c) := by simp only [hlinks]
              rw [h1, List.getElem_append_right (by simp [hlen_dl]; omega)]
              have hsub : π₁.links.length - 1 + q.idx - (π₁.links.dropLast ++ [merged]).length =
                  q.idx - 1 := by simp [hlen_dl]; omega
              simp only [hsub]
              obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hq0
              simp only [hls₂, hr, List.getElem_cons_succ, Nat.succ_sub_one]
            have htake_2 : π₂.links.take q.idx = hd :: tl.take (q.idx - 1) := by
              obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hq0
              simp only [hls₂, hr, List.take_succ_cons, Nat.succ_sub_one]
            rw [htake_c, hget_c, htake_2, hjoin, endpoint_eq_add_displacement]
            simp only [linksDisplacement_append, linksDisplacement_cons, linksDisplacement_nil,
              add_zero, merged, hdir, add_smul]
            have hsplit : π₁.links = π₁.links.dropLast ++ [π₁.links.getLast h1ne] :=
              (List.dropLast_append_getLast h1ne).symm
            conv_rhs => rw [hsplit]
            simp only [linksDisplacement_append, linksDisplacement_cons, linksDisplacement_nil,
              add_zero, hdir, add_assoc]
      · have hlinks : (π₁.concat π₂).links = π₁.links ++ π₂.links := by
          unfold concat
          rw [hls₂]
          exact appendLinks_links_of_ne π₁ (hd :: tl) hadj₂ (fun _ _ ↦ by simpa using hdir)
        have hidx_lt : ∀ q : PathPos π₂,
            π₁.links.length + q.idx < (π₁.concat π₂).links.length := by
          intro q
          rcases q.idx_bound with hq | ⟨hq0, _⟩
          · rw [hlinks, List.length_append]; change q.idx < π₂.links.length at hq; omega
          · change π₂.links.length = 0 at hq0; simp [hls₂] at hq0
        let lift : PathPos π₂ → PathPos (π₁.concat π₂) := fun q ↦ {
          idx := π₁.links.length + q.idx
          param := q.param
          idx_bound := Or.inl (hidx_lt q)
          param_nonneg := q.param_nonneg
          param_le := fun h' ↦ by
            have hqlt : q.idx < π₂.links.length := by
              rcases q.idx_bound with hq | ⟨hq0, _⟩
              · exact hq
              · change π₂.links.length = 0 at hq0; simp [hls₂] at hq0
            have hget_c : (π₁.concat π₂).links[π₁.links.length + q.idx]'h' =
                π₂.links[q.idx]'hqlt := by
              have h1 : (π₁.concat π₂).links[π₁.links.length + q.idx]'h' =
                  (π₁.links ++ π₂.links)[π₁.links.length + q.idx]'(by
                    rw [← hlinks]; exact h') := by simp only [hlinks]
              rw [h1, List.getElem_append_right (by omega)]
              simp
            rw [hget_c]; exact q.param_le hqlt
          param_zero_of_empty := fun h0 ↦ by
            have := hidx_lt q; change (π₁.concat π₂).links.length = 0 at h0; omega }
        refine ⟨lift, ?_, ?_, fun q ↦ by simp only [lift]; omega, ?_⟩
        · intro q₁ q₂ hle
          rw [PathPos.le_iff] at hle ⊢
          simp only [lift]
          rcases hle with hlt | ⟨heq, hple⟩
          · left; omega
          · right; exact ⟨by omega, hple⟩
        · intro p p' hpi _ q
          rw [PathPos.le_iff]
          simp only [lift]
          rcases p.idx_bound with hplt | ⟨hp0, _⟩
          · left; change p.idx < π₁.links.length at hplt; omega
          · exact absurd (List.eq_nil_of_length_eq_zero hp0) h1ne
        · intro q
          have hqlt : q.idx < π₂.links.length := by
            rcases q.idx_bound with hq | ⟨hq0, _⟩
            · exact hq
            · change π₂.links.length = 0 at hq0; simp [hls₂] at hq0
          have hlt_c := hidx_lt q
          rw [evalPos_of_lt (lift q) hlt_c, evalPos_of_lt q hqlt,
            vertex_eq_add_take, vertex_eq_add_take, concat_start]
          dsimp only [lift]
          have htake_c : (π₁.concat π₂).links.take (π₁.links.length + q.idx) =
              π₁.links ++ π₂.links.take q.idx := by
            rw [hlinks, List.take_append]; simp
          have hget_c : (π₁.concat π₂).links[π₁.links.length + q.idx]'hlt_c =
              π₂.links[q.idx]'hqlt := by
            have h1 : (π₁.concat π₂).links[π₁.links.length + q.idx]'hlt_c =
                (π₁.links ++ π₂.links)[π₁.links.length + q.idx]'(by
                  rw [← hlinks]; exact hlt_c) := by simp only [hlinks]
            rw [h1, List.getElem_append_right (by omega)]; simp
          rw [htake_c, hget_c, linksDisplacement_append, hjoin, endpoint_eq_add_displacement]
          simp only [add_assoc]
    · push Not at h1ne
      have hlinks : (π₁.concat π₂).links = π₂.links := by
        unfold concat
        rw [hls₂, appendLinks_links_of_ne π₁ (hd :: tl) hadj₂ (fun hP _ ↦ absurd h1ne hP),
          h1ne, List.nil_append]
      have hidx_lt : ∀ q : PathPos π₂, q.idx < (π₁.concat π₂).links.length := by
        intro q
        rw [hlinks]
        rcases q.idx_bound with hq | ⟨hq0, _⟩
        · exact hq
        · change π₂.links.length = 0 at hq0; simp [hls₂] at hq0
      let lift : PathPos π₂ → PathPos (π₁.concat π₂) := fun q ↦ {
        idx := q.idx, param := q.param, idx_bound := Or.inl (hidx_lt q),
        param_nonneg := q.param_nonneg,
        param_le := fun h' ↦ by
          have hqlt : q.idx < π₂.links.length := by rw [← hlinks]; exact h'
          have hget : (π₁.concat π₂).links[q.idx]'h' = π₂.links[q.idx]'hqlt := by
            simp only [hlinks]
          rw [hget]; exact q.param_le hqlt
        param_zero_of_empty := fun h0 ↦ by
          have := hidx_lt q; change (π₁.concat π₂).links.length = 0 at h0; omega }
      refine ⟨lift, ?_, ?_, fun q ↦ by simp only [lift]; omega, ?_⟩
      · intro q₁ q₂ hle; rw [PathPos.le_iff] at hle ⊢; exact hle
      · intro p p' hpi hpp q
        rw [PathPos.le_iff]
        simp only [lift]
        have hp0 : π₁.length = 0 := by change π₁.links.length = 0; simp [h1ne]
        have hpidx : p.idx = 0 := by
          rcases p.idx_bound with hlt | ⟨_, h⟩
          · change p.idx < π₁.links.length at hlt; simp [h1ne] at hlt
          · exact h
        have hpp0 : p.param = 0 := p.param_zero_of_empty hp0
        rw [hpi, hpidx, hpp, hpp0]
        by_cases hq0 : q.idx = 0
        · right; exact ⟨hq0.symm, q.param_nonneg⟩
        · left; omega
      · intro q
        have hlt_c := hidx_lt q
        have hqlt : q.idx < π₂.links.length := by rw [← hlinks]; exact hlt_c
        rw [evalPos_of_lt (lift q) hlt_c, evalPos_of_lt q hqlt,
          vertex_eq_add_take, vertex_eq_add_take, concat_start]
        dsimp only [lift]
        have htake : (π₁.concat π₂).links.take q.idx = π₂.links.take q.idx := by rw [hlinks]
        have hget : (π₁.concat π₂).links[q.idx]'hlt_c = π₂.links[q.idx]'hqlt := by
          simp only [hlinks]
        rw [htake, hget, hjoin, endpoint_eq_add_displacement, h1ne, linksDisplacement_nil, add_zero]

/-- Prefix of `π` from `π.start` up to a position `pos : PathPos π`. -/
public def takePos (π : COrientedPath C) (pos : PathPos π) : COrientedPath C :=
  if h : pos.idx < π.links.length then
    { start := π.start
      links := π.links.take pos.idx ++
        [⟨(π.links[pos.idx]'h).dir, pos.param, (π.links[pos.idx]'h).dir_mem, pos.param_nonneg⟩]
      adj_ne := by
        intro i hi
        have hlen_t : (π.links.take pos.idx).length = pos.idx :=
          List.length_take_of_le (le_of_lt h)
        simp only [List.length_append, hlen_t, List.length_singleton] at hi
        rw [List.getElem_append_left (by rw [hlen_t]; omega), List.getElem_take]
        by_cases hlast : i + 1 < pos.idx
        · rw [List.getElem_append_left (by rw [hlen_t]; exact hlast), List.getElem_take]
          exact π.adj_ne i (by omega)
        · rw [List.getElem_append_right (by rw [hlen_t]; omega)]
          have h0 : i + 1 - (π.links.take pos.idx).length = 0 := by rw [hlen_t]; omega
          simp only [h0, List.getElem_singleton]
          have heq : i + 1 = pos.idx := by omega
          have hget : π.links[pos.idx]'h = π.links[i + 1]'(by omega) := by congr 1; exact heq.symm
          rw [hget]
          exact π.adj_ne i (by omega) }
  else
    π

/-- Starting point of `takePos`. -/
public theorem takePos_start (π : COrientedPath C) (pos : PathPos π) :
    (π.takePos pos).start = π.start := by
  unfold takePos; split_ifs <;> rfl

/-- Endpoint of `takePos` is `π.evalPos pos`. -/
public theorem takePos_endpoint (π : COrientedPath C) (pos : PathPos π) :
    (π.takePos pos).endpoint = π.evalPos pos := by
  unfold takePos
  split_ifs with h
  · rw [evalPos_of_lt pos h, endpoint_eq_add_displacement, vertex_eq_add_take]
    simp [linksDisplacement_append, add_assoc]
  · rw [evalPos_of_not_lt pos h]
    rcases pos.idx_bound with hlt | ⟨h0, _⟩
    · exact absurd hlt h
    · have hnil : π.links = [] := List.eq_nil_of_length_eq_zero h0
      rw [endpoint_eq_add_displacement, hnil, linksDisplacement_nil, add_zero]

/-- Length of `takePos` on a nonempty path is `pos.idx + 1`. -/
public theorem takePos_length_of_lt (π : COrientedPath C) (pos : PathPos π)
    (h : pos.idx < π.links.length) :
    (π.takePos pos).length = pos.idx + 1 := by
  unfold takePos length
  rw [dite_eq_left h]
  simp [List.length_take_of_le (le_of_lt h)]

/-- `takePos` equals `π` when `¬ pos.idx < π.links.length`. -/
public theorem takePos_eq_self_of_not_lt (π : COrientedPath C) (pos : PathPos π)
    (h : ¬ pos.idx < π.links.length) :
    π.takePos pos = π := by
  unfold takePos; simp [h]

/-- `takePos` is nonempty when `pos.idx < π.links.length`. -/
public theorem takePos_links_ne_nil (π : COrientedPath C) (pos : PathPos π)
    (h : pos.idx < π.links.length) :
    (π.takePos pos).links ≠ [] := by
  unfold takePos; rw [dite_eq_left h]; simp

/-- Last direction of `takePos` is `(π.links[pos.idx]).dir`. -/
public theorem takePos_lastDir (π : COrientedPath C) (pos : PathPos π)
    (h : pos.idx < π.links.length) :
    (π.takePos pos).lastDir (π.takePos_links_ne_nil pos h) = (π.links[pos.idx]'h).dir := by
  rw [lastDir_eq_getLast]
  unfold takePos
  simp [h]

/-- Any position `p ≤ pos` on `π` lifts to `π.takePos pos` with identical `idx`, `param`, and
`evalPos`. -/
public theorem exists_liftPos_takePos (π : COrientedPath C) (pos p : PathPos π)
    (hle : PathPos.le p pos) :
    ∃ p' : PathPos (π.takePos pos),
      p'.idx = p.idx ∧ p'.param = p.param ∧ (π.takePos pos).evalPos p' = π.evalPos p := by
  by_cases h : pos.idx < π.links.length
  · have hlen_tp : (π.takePos pos).links.length = pos.idx + 1 := π.takePos_length_of_lt pos h
    have hp_le_idx : p.idx ≤ pos.idx := by
      rw [PathPos.le_iff] at hle
      rcases hle with hlt | ⟨heq, _⟩ <;> omega
    have hplt : p.idx < π.links.length := lt_of_le_of_lt hp_le_idx h
    have hplt' : p.idx < (π.takePos pos).links.length := by omega
    have hlen_t : (π.links.take pos.idx).length = pos.idx := List.length_take_of_le (le_of_lt h)
    have hlinks : (π.takePos pos).links = π.links.take pos.idx ++
        [⟨(π.links[pos.idx]'h).dir, pos.param,
          (π.links[pos.idx]'h).dir_mem, pos.param_nonneg⟩] := by
      unfold takePos; simp [h]
    have htake : (π.takePos pos).links.take p.idx = π.links.take p.idx := by
      rw [hlinks, List.take_append_of_le_length (by rw [hlen_t]; exact hp_le_idx), List.take_take,
        Nat.min_eq_left hp_le_idx]
    have hdir : ((π.takePos pos).links[p.idx]'hplt').dir = (π.links[p.idx]'hplt).dir := by
      have h1 : (π.takePos pos).links[p.idx]'hplt' =
          (π.links.take pos.idx ++ [⟨(π.links[pos.idx]'h).dir, pos.param,
            (π.links[pos.idx]'h).dir_mem, pos.param_nonneg⟩])[p.idx]'(by
            rw [← hlinks]; exact hplt') := by simp only [hlinks]
      rw [h1]
      rcases eq_or_lt_of_le hp_le_idx with heq | hlt'
      · rw [List.getElem_append_right (by rw [hlen_t]; omega)]
        have h0 : p.idx - (π.links.take pos.idx).length = 0 := by rw [hlen_t]; omega
        simp only [h0, List.getElem_singleton]
        have hget : π.links[pos.idx]'h = π.links[p.idx]'hplt := by congr 1; exact heq.symm
        rw [hget]
      · rw [List.getElem_append_left (by rw [hlen_t]; exact hlt'), List.getElem_take]
    have hparam_le : p.param ≤ ((π.takePos pos).links[p.idx]'hplt').len := by
      have h1 : (π.takePos pos).links[p.idx]'hplt' =
          (π.links.take pos.idx ++ [⟨(π.links[pos.idx]'h).dir, pos.param,
            (π.links[pos.idx]'h).dir_mem, pos.param_nonneg⟩])[p.idx]'(by
            rw [← hlinks]; exact hplt') := by simp only [hlinks]
      rw [h1]
      rcases eq_or_lt_of_le hp_le_idx with heq | hlt'
      · rw [List.getElem_append_right (by rw [hlen_t]; omega)]
        have h0 : p.idx - (π.links.take pos.idx).length = 0 := by rw [hlen_t]; omega
        simp only [h0, List.getElem_singleton]
        rw [PathPos.le_iff] at hle
        rcases hle with hlt'' | ⟨_, hple⟩
        · omega
        · exact hple
      · rw [List.getElem_append_left (by rw [hlen_t]; exact hlt'), List.getElem_take]
        exact p.param_le hplt
    refine ⟨{
      idx := p.idx, param := p.param, idx_bound := Or.inl hplt',
      param_nonneg := p.param_nonneg, param_le := fun _ ↦ hparam_le,
      param_zero_of_empty := fun he ↦ by change (π.takePos pos).links.length = 0 at he; omega },
      rfl, rfl, ?_⟩
    rw [evalPos_of_lt _ hplt', evalPos_of_lt p hplt, vertex_eq_add_take, vertex_eq_add_take,
      takePos_start, htake, hdir]
  · have htp : π = π.takePos pos := (π.takePos_eq_self_of_not_lt pos h).symm
    exact ⟨castPathPos htp p, castPathPos_idx htp p, castPathPos_param htp p,
      castPathPos_evalPos htp p⟩

/-- Suffix of `π` starting at `π.evalPos pos` and ending at `π.endpoint`. -/
public def dropPos (π : COrientedPath C) (pos : PathPos π) : COrientedPath C :=
  if h : pos.idx < π.links.length then
    { start := π.evalPos pos
      links := ⟨(π.links[pos.idx]'h).dir, (π.links[pos.idx]'h).len - pos.param,
        (π.links[pos.idx]'h).dir_mem, sub_nonneg.2 (pos.param_le h)⟩ ::
        π.links.drop (pos.idx + 1)
      adj_ne := by
        intro i hi
        simp only [List.length_cons, List.length_drop] at hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_drop]
          exact π.adj_ne pos.idx (by omega)
        | succ k =>
          simp only [List.getElem_cons_succ, List.getElem_drop]
          have hget : π.links[pos.idx + 1 + (k + 1)]'(by omega) =
              π.links[(pos.idx + 1 + k) + 1]'(by omega) := by congr 1
          rw [hget]
          exact π.adj_ne (pos.idx + 1 + k) (by omega) }
  else
    π

/-- Starting point of `dropPos` is `π.evalPos pos`. -/
public theorem dropPos_start (π : COrientedPath C) (pos : PathPos π) :
    (π.dropPos pos).start = π.evalPos pos := by
  unfold dropPos
  split_ifs with h
  · rfl
  · rw [evalPos_of_not_lt pos h]

/-- Endpoint of `dropPos` is `π.endpoint`. -/
public theorem dropPos_endpoint (π : COrientedPath C) (pos : PathPos π) :
    (π.dropPos pos).endpoint = π.endpoint := by
  unfold dropPos
  split_ifs with h
  · rw [endpoint_eq_add_displacement, endpoint_eq_add_displacement,
      evalPos_of_lt pos h, vertex_eq_add_take]
    simp only [linksDisplacement_cons]
    have hsplit : π.links =
        π.links.take pos.idx ++ [π.links[pos.idx]'h] ++ π.links.drop (pos.idx + 1) := by
      have h1 := List.take_append_drop pos.idx π.links
      have h2 : π.links.drop pos.idx = π.links[pos.idx]'h :: π.links.drop (pos.idx + 1) :=
        List.drop_eq_getElem_cons h
      rw [h2] at h1
      rw [List.append_assoc, List.singleton_append]
      exact h1.symm
    conv_rhs => rw [hsplit]
    simp only [linksDisplacement_append, linksDisplacement_cons, linksDisplacement_nil, add_zero]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · rfl

/-- Length of `dropPos` when `pos.idx < π.links.length` is `π.length - pos.idx`. -/
public theorem dropPos_length_of_lt (π : COrientedPath C) (pos : PathPos π)
    (h : pos.idx < π.links.length) :
    (π.dropPos pos).length = π.length - pos.idx := by
  unfold dropPos length
  rw [dite_eq_left h]
  simp only [List.length_cons, List.length_drop]
  omega

/-- Lifting positions `q ≥ pos` from `π` into `π.dropPos pos`. -/
public theorem exists_liftPos_dropPos (π : COrientedPath C) (pos : PathPos π) :
    ∃ lift : { q : PathPos π // PathPos.le pos q } → PathPos (π.dropPos pos),
      (∀ q₁ q₂, PathPos.le q₁.1 q₂.1 → PathPos.le (lift q₁) (lift q₂)) ∧
      (∀ q, (lift q).idx = q.1.idx - pos.idx) ∧
      ∀ q, (π.dropPos pos).evalPos (lift q) = π.evalPos q.1 := by
  by_cases h : pos.idx < π.links.length
  · have hlen_d : (π.dropPos pos).links.length = π.links.length - pos.idx :=
      π.dropPos_length_of_lt pos h
    let firstLink : Link C := ⟨(π.links[pos.idx]'h).dir, (π.links[pos.idx]'h).len - pos.param,
      (π.links[pos.idx]'h).dir_mem, sub_nonneg.2 (pos.param_le h)⟩
    have hlinks : (π.dropPos pos).links = firstLink :: π.links.drop (pos.idx + 1) := by
      unfold dropPos; simp [h, firstLink]
    have hq_ge : ∀ q : { q : PathPos π // PathPos.le pos q }, pos.idx ≤ q.1.idx := fun q ↦ by
      have h2 := (PathPos.le_iff pos q.1).1 q.2
      rcases h2 with hlt | ⟨heq, _⟩ <;> omega
    have hq_lt : ∀ q : { q : PathPos π // PathPos.le pos q }, q.1.idx < π.links.length := fun q ↦ by
      rcases q.1.idx_bound with hq | ⟨h0, _⟩
      · exact hq
      · change π.links.length = 0 at h0; omega
    have hidx_lt : ∀ q : { q : PathPos π // PathPos.le pos q },
        q.1.idx - pos.idx < (π.dropPos pos).links.length := fun q ↦ by
      have := hq_ge q; have := hq_lt q; omega
    let lift : { q : PathPos π // PathPos.le pos q } → PathPos (π.dropPos pos) := fun q ↦ {
      idx := q.1.idx - pos.idx
      param := if q.1.idx = pos.idx then q.1.param - pos.param else q.1.param
      idx_bound := Or.inl (hidx_lt q)
      param_nonneg := by
        split_ifs with heq
        · have h2 := (PathPos.le_iff pos q.1).1 q.2
          rcases h2 with hlt | ⟨_, hple⟩
          · omega
          · exact sub_nonneg.2 hple
        · exact q.1.param_nonneg
      param_le := fun h' ↦ by
        have h1 : (π.dropPos pos).links[q.1.idx - pos.idx]'h' =
            (firstLink :: π.links.drop (pos.idx + 1))[q.1.idx - pos.idx]'(by
              rw [← hlinks]; exact h') := by simp only [hlinks]
        rw [h1]
        split_ifs with heq
        · have hsub : q.1.idx - pos.idx = 0 := by omega
          simp only [hsub, List.getElem_cons_zero, firstLink]
          have hple := q.1.param_le (hq_lt q)
          have hget : π.links[q.1.idx]'(hq_lt q) = π.links[pos.idx]'h := by congr 1
          rw [hget] at hple; linarith
        · have hge := hq_ge q
          have hqlt := hq_lt q
          obtain ⟨r, hsub⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q.1.idx - pos.idx ≠ 0)
          simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
          have hr : pos.idx + 1 + r = q.1.idx := by omega
          have hget : π.links[pos.idx + 1 + r]'(by omega) = π.links[q.1.idx]'hqlt := by
            congr 1
          rw [hget]; exact q.1.param_le hqlt
      param_zero_of_empty := fun h0 ↦ by
        have := hidx_lt q; change (π.dropPos pos).links.length = 0 at h0; omega }
    refine ⟨lift, ?_, fun _ ↦ rfl, ?_⟩
    · intro q₁ q₂ hle
      have hge1 := hq_ge q₁; have hge2 := hq_ge q₂
      rw [PathPos.le_iff] at hle ⊢
      simp only [lift]
      rcases hle with hlt | ⟨heq, hple⟩
      · left; omega
      · right; refine ⟨by omega, ?_⟩
        rw [heq]; split_ifs <;> linarith
    · intro q
      have hlt_d := hidx_lt q
      have hqlt := hq_lt q
      have hge := hq_ge q
      rw [evalPos_of_lt (lift q) hlt_d, evalPos_of_lt q.1 hqlt,
        vertex_eq_add_take, vertex_eq_add_take, dropPos_start, evalPos_of_lt pos h,
        vertex_eq_add_take]
      dsimp only [lift]
      split_ifs with heq
      · have hsub : q.1.idx - pos.idx = 0 := by omega
        have hget : (π.dropPos pos).links[q.1.idx - pos.idx]'hlt_d = firstLink := by
          simp only [hlinks, hsub, List.getElem_cons_zero]
        rw [hget, hsub, List.take_zero, linksDisplacement_nil, add_zero]
        have hget2 : π.links[q.1.idx]'hqlt = π.links[pos.idx]'h := by congr 1
        have htake_eq : π.links.take q.1.idx = π.links.take pos.idx := by rw [heq]
        rw [hget2, htake_eq]
        simp only [firstLink]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · obtain ⟨r, hsub⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q.1.idx - pos.idx ≠ 0)
        have hr : pos.idx + 1 + r = q.1.idx := by omega
        have htake_d : (π.dropPos pos).links.take (q.1.idx - pos.idx) =
            firstLink :: (π.links.drop (pos.idx + 1)).take r := by
          rw [hlinks, hsub]; simp
        have hget_d : (π.dropPos pos).links[q.1.idx - pos.idx]'hlt_d =
            π.links[q.1.idx]'hqlt := by
          have h1 : (π.dropPos pos).links[q.1.idx - pos.idx]'hlt_d =
              (firstLink :: π.links.drop (pos.idx + 1))[q.1.idx - pos.idx]'(by
                rw [← hlinks]; exact hlt_d) := by simp only [hlinks]
          rw [h1]; simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
          congr 1
        rw [htake_d, hget_d, linksDisplacement_cons]
        have htake_q : π.links.take q.1.idx =
            π.links.take pos.idx ++ [π.links[pos.idx]'h] ++
              (π.links.drop (pos.idx + 1)).take r := by
          have h1 : π.links.take q.1.idx =
              π.links.take (pos.idx + 1) ++ (π.links.drop (pos.idx + 1)).take r := by
            rw [← hr, List.take_add]
          rw [h1, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some]
        rw [htake_q, linksDisplacement_append, linksDisplacement_append,
          linksDisplacement_cons, linksDisplacement_nil, add_zero]
        simp only [firstLink]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · have hdp : π = π.dropPos pos := (by unfold dropPos; simp [h] : π.dropPos pos = π).symm
    have hp0 : pos.idx = 0 := by
      rcases pos.idx_bound with hlt | ⟨_, h0⟩
      · exact absurd hlt h
      · exact h0
    exact ⟨fun q ↦ castPathPos hdp q.1, fun q₁ q₂ hle ↦ castPathPos_le hdp q₁.1 q₂.1 hle,
      fun q ↦ by rw [castPathPos_idx, hp0, Nat.sub_zero],
      fun q ↦ castPathPos_evalPos hdp q.1⟩

/-- Eliminate zero-length links and merge adjacent same-orientation links (`main.tex:199`). -/
public noncomputable def simplify (π : COrientedPath C) : COrientedPath C :=
  (⟨π.start, [], fun _ h ↦ by simp at h⟩ : COrientedPath C).appendLinks
    (π.links.filter (fun l ↦ decide (0 < l.len)))

/-- `simplify` preserves `start`. -/
public theorem simplify_start (π : COrientedPath C) : π.simplify.start = π.start :=
  appendLinks_start _ _

/-- Filtering out zero-length links preserves `linksDisplacement`. -/
private theorem linksDisplacement_filter_pos (ls : List (Link C)) :
    linksDisplacement (ls.filter (fun l ↦ decide (0 < l.len))) = linksDisplacement ls := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    by_cases hpos : 0 < l.len
    · simp [hpos, ih]
    · have h0 : l.len = 0 := le_antisymm (le_of_not_gt hpos) l.len_nonneg
      simp [h0, ih]

/-- `simplify` preserves `endpoint`. -/
public theorem simplify_endpoint (π : COrientedPath C) : π.simplify.endpoint = π.endpoint := by
  unfold simplify
  rw [appendLinks_endpoint, endpoint_eq_add_displacement, endpoint_eq_add_displacement,
    linksDisplacement_nil, add_zero, linksDisplacement_filter_pos]

/-- `simplify` does not increase path length. -/
public theorem simplify_length_le (π : COrientedPath C) : π.simplify.length ≤ π.length := by
  unfold simplify
  have h1 := appendLinks_length_le (⟨π.start, [], fun _ h ↦ by simp at h⟩ : COrientedPath C)
    (π.links.filter (fun l ↦ decide (0 < l.len)))
  have h2 : (π.links.filter (fun l ↦ decide (0 < l.len))).length ≤ π.links.length :=
    List.length_filter_le _ _
  change (appendLinks _ _).links.length ≤ 0 + _ at h1
  change (appendLinks _ _).links.length ≤ π.links.length
  omega

/-- `simplify` yields a path with strictly positive link lengths. -/
public theorem simplify_allLinksPos (π : COrientedPath C) : π.simplify.AllLinksPos := by
  have hpush_pos : ∀ (P : COrientedPath C) (l : Link C),
      P.AllLinksPos → 0 < l.len → (P.pushLink l).AllLinksPos := by
    intro P l hP hl
    rw [allLinksPos_iff] at hP ⊢
    intro x hx
    by_cases hne : P.links = []
    · rw [P.pushLink_links_of_nil l hne, List.mem_singleton] at hx
      rw [hx]; exact hl
    · by_cases heq : (P.links.getLast hne).dir = l.dir
      · rw [P.pushLink_links_of_eq l hne heq, List.mem_append, List.mem_singleton] at hx
        rcases hx with h1 | h2
        · exact hP x (List.mem_of_mem_dropLast h1)
        · rw [h2]; dsimp; linarith [(P.links.getLast hne).len_nonneg]
      · rw [P.pushLink_links_of_ne l hne heq, List.mem_append, List.mem_singleton] at hx
        rcases hx with h1 | h2
        · exact hP x h1
        · rw [h2]; exact hl
  have happ_pos : ∀ (P : COrientedPath C) (ls : List (Link C)),
      P.AllLinksPos → (∀ l ∈ ls, 0 < l.len) → (P.appendLinks ls).AllLinksPos := by
    intro P ls
    induction ls generalizing P with
    | nil => intro hP _; exact hP
    | cons l ls ih =>
      intro hP hls
      rw [appendLinks_cons]
      exact ih (P.pushLink l) (hpush_pos P l hP (hls l List.mem_cons_self))
        (fun x hx ↦ hls x (List.mem_cons_of_mem l hx))
  unfold simplify
  apply happ_pos
  · rw [allLinksPos_iff]; intro x hx; simp at hx
  · intro l hl
    exact of_decide_eq_true (List.mem_filter.1 hl).2

/-- Associativity of `appendLinks` with `pushLink`. -/
private theorem appendLinks_pushLink_eq (P Q : COrientedPath C) (r : Link C) :
    P.appendLinks (Q.pushLink r).links = (P.appendLinks Q.links).pushLink r := by
  by_cases hQ : Q.links = []
  · rw [Q.pushLink_links_of_nil r hQ, hQ, appendLinks_nil, appendLinks_cons, appendLinks_nil]
  · by_cases heq : (Q.links.getLast hQ).dir = r.dir
    · have hsplit : Q.links = Q.links.dropLast ++ [Q.links.getLast hQ] :=
        (List.dropLast_append_getLast hQ).symm
      rw [Q.pushLink_links_of_eq r hQ heq, appendLinks_append, appendLinks_cons, appendLinks_nil]
      conv_rhs => rw [hsplit, appendLinks_append, appendLinks_cons, appendLinks_nil]
      let A := P.appendLinks Q.links.dropLast
      let q := Q.links.getLast hQ
      let qr : Link C := ⟨q.dir, q.len + r.len, q.dir_mem, add_nonneg q.len_nonneg r.len_nonneg⟩
      change A.pushLink qr = (A.pushLink q).pushLink r
      ext1
      · rw [pushLink_start, pushLink_start, pushLink_start]
      · by_cases hA : A.links = []
        · have hAq : (A.pushLink q).links = [q] := A.pushLink_links_of_nil q hA
          have hAq_ne : (A.pushLink q).links ≠ [] := A.pushLink_links_ne_nil q
          have hAq_last : ((A.pushLink q).links.getLast hAq_ne).dir = r.dir := by
            have := A.pushLink_lastDir q; rw [lastDir_eq_getLast] at this; rw [this, heq]
          rw [A.pushLink_links_of_nil qr hA, (A.pushLink q).pushLink_links_of_eq r hAq_ne hAq_last]
          simp only [hAq, List.dropLast_singleton, List.nil_append, List.getLast_singleton, qr]
        · by_cases hAeq : (A.links.getLast hA).dir = q.dir
          · have hAq_ne : (A.pushLink q).links ≠ [] := A.pushLink_links_ne_nil q
            have hAq_last : ((A.pushLink q).links.getLast hAq_ne).dir = r.dir := by
              have := A.pushLink_lastDir q; rw [lastDir_eq_getLast] at this; rw [this, heq]
            have hAq_eq := A.pushLink_links_of_eq q hA hAeq
            rw [A.pushLink_links_of_eq qr hA hAeq,
              (A.pushLink q).pushLink_links_of_eq r hAq_ne hAq_last]
            have hdl : (A.pushLink q).links.dropLast = A.links.dropLast := by
              rw [hAq_eq, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
              simp
            have hgl : (A.pushLink q).links.getLast hAq_ne =
                ⟨(A.links.getLast hA).dir, (A.links.getLast hA).len + q.len,
                  (A.links.getLast hA).dir_mem,
                  add_nonneg (A.links.getLast hA).len_nonneg q.len_nonneg⟩ := by
              simp [hAq_eq]
            simp only [hdl, hgl, qr, add_assoc]
          · have hAq_ne : (A.pushLink q).links ≠ [] := A.pushLink_links_ne_nil q
            have hAq_last : ((A.pushLink q).links.getLast hAq_ne).dir = r.dir := by
              have := A.pushLink_lastDir q; rw [lastDir_eq_getLast] at this; rw [this, heq]
            have hAq_eq := A.pushLink_links_of_ne q hA hAeq
            rw [A.pushLink_links_of_ne qr hA hAeq,
              (A.pushLink q).pushLink_links_of_eq r hAq_ne hAq_last]
            have hdl : (A.pushLink q).links.dropLast = A.links := by
              rw [hAq_eq, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
              simp
            have hgl : (A.pushLink q).links.getLast hAq_ne = q := by simp [hAq_eq]
            simp only [hdl, hgl, qr]
    · rw [Q.pushLink_links_of_ne r hQ heq, appendLinks_append, appendLinks_cons, appendLinks_nil]

/-- `appendLinks` is associative with respect to `concat`. -/
private theorem appendLinks_appendLinks (P : COrientedPath C) (s : Plane) (ls : List (Link C)) :
    P.appendLinks ((⟨s, [], fun _ h ↦ by simp at h⟩ : COrientedPath C).appendLinks ls).links =
      P.appendLinks ls := by
  refine List.reverseRecOn ls (by simp) (fun tl hd ih ↦ ?_)
  rw [appendLinks_append, appendLinks_cons, appendLinks_nil, appendLinks_pushLink_eq, ih,
    appendLinks_append, appendLinks_cons, appendLinks_nil]

/-- `simplify` preserves `VisitsInOrder`. -/
public theorem simplify_visitsInOrder {m : ℕ} (π : COrientedPath C)
    (segs : Fin m → OrientedSegment C) (hvis : π.VisitsInOrder segs) :
    π.simplify.VisitsInOrder segs := by
  let simpOf (s : Plane) (ls : List (Link C)) : COrientedPath C :=
    (⟨s, [], fun _ h ↦ by simp at h⟩ : COrientedPath C).appendLinks
      (ls.filter (fun l ↦ decide (0 < l.len)))
  have hsimp_start : ∀ s ls, (simpOf s ls).start = s := fun s ls ↦ appendLinks_start _ _
  have hgen : ∀ (s : Plane) (ls : List (Link C)),
      ∃ f : (k : ℕ) → (hk : k < ls.length) → (t : ℝ) → (0 ≤ t) → (t ≤ (ls[k]'hk).len) →
        PathPos (simpOf s ls),
        (∀ k₁ hk₁ t₁ ht₁0 ht₁l k₂ hk₂ t₂ ht₂0 ht₂l,
          (k₁ < k₂ ∨ (k₁ = k₂ ∧ t₁ ≤ t₂)) →
          PathPos.le (f k₁ hk₁ t₁ ht₁0 ht₁l) (f k₂ hk₂ t₂ ht₂0 ht₂l)) ∧
        (∀ k hk t ht0 htl,
          (simpOf s ls).evalPos (f k hk t ht0 htl) =
            s + linksDisplacement (ls.take k) + t • (ls[k]'hk).dir) := by
    intro s ls
    induction ls generalizing s with
    | nil =>
      exact ⟨fun k hk ↦ absurd hk (Nat.not_lt_zero k),
        fun k₁ hk₁ ↦ absurd hk₁ (Nat.not_lt_zero k₁),
        fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
    | cons l rest ih =>
      by_cases hpos : 0 < l.len
      · let P₁ : COrientedPath C := ⟨s, [l], fun _ h ↦ by simp at h⟩
        let P₂ : COrientedPath C := simpOf (s + l.len • l.dir) rest
        have hceq : simpOf s (l :: rest) = P₁.concat P₂ := by
          unfold simpOf concat
          have hfilt : (l :: rest).filter (fun x ↦ decide (0 < x.len)) =
              l :: rest.filter (fun x ↦ decide (0 < x.len)) := by simp [hpos]
          rw [hfilt, appendLinks_cons]
          have hp1 : (⟨s, [], fun _ h ↦ by simp at h⟩ : COrientedPath C).pushLink l = P₁ := by
            ext1
            · exact pushLink_start _ l
            · exact pushLink_links_of_nil _ l rfl
          rw [hp1, ← appendLinks_appendLinks P₁ (s + l.len • l.dir)]
        have hjoin : P₂.start = P₁.endpoint := by
          rw [hsimp_start, endpoint_eq_add_displacement]; simp [P₁]
        obtain ⟨f_rest, hf_mono, hf_eval⟩ := ih (s + l.len • l.dir)
        obtain ⟨liftR, hR_mono, hR_dom, _, hR_eval⟩ := P₁.exists_liftPos_concat_right P₂ hjoin
        let pos₁ (t : ℝ) (ht0 : 0 ≤ t) (htl : t ≤ l.len) : PathPos P₁ := {
          idx := 0, param := t, idx_bound := Or.inl (by change 0 < P₁.links.length; simp [P₁]),
          param_nonneg := ht0, param_le := fun _ ↦ htl,
          param_zero_of_empty := fun h0 ↦ by change P₁.links.length = 0 at h0; simp [P₁] at h0 }
        have hliftL : ∀ (t : ℝ) (_ : 0 ≤ t) (_ : t ≤ l.len), ∃ q : PathPos (P₁.concat P₂),
            q.idx = 0 ∧ q.param = t ∧ (P₁.concat P₂).evalPos q = s + t • l.dir := by
          intro t ht0 htl
          obtain ⟨q, h1, h2, h3⟩ := P₁.exists_liftPos_appendLinks P₂.links (pos₁ t ht0 htl)
          have hlt1 : (pos₁ t ht0 htl).idx < P₁.links.length := by simp [P₁, pos₁]
          refine ⟨q, h1, h2, h3.trans ?_⟩
          rw [evalPos_of_lt (pos₁ t ht0 htl) hlt1]
          simp [P₁, pos₁]
        choose liftL hL_i hL_p hL_e using hliftL
        let f : (k : ℕ) → (hk : k < (l :: rest).length) → (t : ℝ) → (0 ≤ t) →
            (t ≤ ((l :: rest)[k]'hk).len) → PathPos (simpOf s (l :: rest)) :=
          fun k hk t ht0 htl ↦
            match k with
            | 0 => castPathPos hceq.symm (liftL t ht0 htl)
            | k' + 1 =>
              castPathPos hceq.symm (liftR (f_rest k' (by simp at hk; omega) t ht0 htl))
        refine ⟨f, ?_, ?_⟩
        · intro k₁ hk₁ t₁ ht₁0 ht₁l k₂ hk₂ t₂ ht₂0 ht₂l hord
          cases k₁ with
          | zero =>
            cases k₂ with
            | zero =>
              have hle : t₁ ≤ t₂ := by
                rcases hord with h | ⟨_, h⟩
                · omega
                · exact h
              dsimp only [f]
              have h1 : PathPos.le (liftL t₁ ht₁0 ht₁l) (liftL t₂ ht₂0 ht₂l) := by
                rw [PathPos.le_iff]; right
                rw [hL_i, hL_i, hL_p, hL_p]; exact ⟨rfl, hle⟩
              exact castPathPos_le hceq.symm _ _ h1
            | succ k₂' =>
              dsimp only [f]
              have h1 := hR_dom (pos₁ t₁ ht₁0 ht₁l) (liftL t₁ ht₁0 ht₁l) (hL_i _ _ _) (hL_p _ _ _)
                (f_rest k₂' (by simp at hk₂; omega) t₂ ht₂0 ht₂l)
              exact castPathPos_le hceq.symm _ _ h1
          | succ k₁' =>
            cases k₂ with
            | zero => exfalso; rcases hord with h | ⟨h, _⟩ <;> omega
            | succ k₂' =>
              dsimp only [f]
              have hord' : k₁' < k₂' ∨ (k₁' = k₂' ∧ t₁ ≤ t₂) := by
                rcases hord with h | ⟨h1, h2⟩
                · left; omega
                · right; exact ⟨by omega, h2⟩
              have h1 := hR_mono _ _ (hf_mono k₁' (by simp at hk₁; omega) t₁ ht₁0 ht₁l
                k₂' (by simp at hk₂; omega) t₂ ht₂0 ht₂l hord')
              exact castPathPos_le hceq.symm _ _ h1
        · intro k hk t ht0 htl
          cases k with
          | zero =>
            dsimp only [f]
            rw [castPathPos_evalPos, hL_e]; simp
          | succ k' =>
            dsimp only [f]
            rw [castPathPos_evalPos, hR_eval, hf_eval]
            simp [add_assoc]
      · have hl0 : l.len = 0 := le_antisymm (le_of_not_gt hpos) l.len_nonneg
        have hceq : simpOf s (l :: rest) = simpOf s rest := by
          unfold simpOf; simp [hpos]
        obtain ⟨f_rest, hf_mono, hf_eval⟩ := ih s
        let startPos : PathPos (simpOf s rest) := {
          idx := 0, param := 0,
          idx_bound := by
            by_cases h0 : (simpOf s rest).links.length = 0
            · exact Or.inr ⟨h0, rfl⟩
            · exact Or.inl (by change 0 < (simpOf s rest).links.length; omega)
          param_nonneg := le_rfl
          param_le := fun h ↦ ((simpOf s rest).links[0]'h).len_nonneg
          param_zero_of_empty := fun _ ↦ rfl }
        have hstart_le : ∀ q : PathPos (simpOf s rest), PathPos.le startPos q := by
          intro q
          rw [PathPos.le_iff]; dsimp only [startPos]
          by_cases hq0 : q.idx = 0
          · right; exact ⟨hq0.symm, q.param_nonneg⟩
          · left; omega
        have hstart_eval : (simpOf s rest).evalPos startPos = s := by
          by_cases hlt : startPos.idx < (simpOf s rest).links.length
          · rw [evalPos_of_lt startPos hlt]; simp [startPos, hsimp_start]
          · rw [evalPos_of_not_lt startPos hlt, hsimp_start]
        let f : (k : ℕ) → (hk : k < (l :: rest).length) → (t : ℝ) → (0 ≤ t) →
            (t ≤ ((l :: rest)[k]'hk).len) → PathPos (simpOf s (l :: rest)) :=
          fun k hk t ht0 htl ↦
            match k with
            | 0 => castPathPos hceq.symm startPos
            | k' + 1 => castPathPos hceq.symm (f_rest k' (by simp at hk; omega) t ht0 htl)
        refine ⟨f, ?_, ?_⟩
        · intro k₁ hk₁ t₁ ht₁0 ht₁l k₂ hk₂ t₂ ht₂0 ht₂l hord
          cases k₁ with
          | zero =>
            cases k₂ with
            | zero => dsimp only [f]; exact castPathPos_le hceq.symm _ _ (PathPos.le_refl _)
            | succ k₂' => dsimp only [f]; exact castPathPos_le hceq.symm _ _ (hstart_le _)
          | succ k₁' =>
            cases k₂ with
            | zero => exfalso; rcases hord with h | ⟨h, _⟩ <;> omega
            | succ k₂' =>
              dsimp only [f]
              have hord' : k₁' < k₂' ∨ (k₁' = k₂' ∧ t₁ ≤ t₂) := by
                rcases hord with h | ⟨h1, h2⟩
                · left; omega
                · right; exact ⟨by omega, h2⟩
              exact castPathPos_le hceq.symm _ _ (hf_mono k₁' (by simp at hk₁; omega) t₁ ht₁0 ht₁l
                k₂' (by simp at hk₂; omega) t₂ ht₂0 ht₂l hord')
        · intro k hk t ht0 htl
          cases k with
          | zero =>
            dsimp only [f]
            have ht : t = 0 := by simp [hl0] at htl; linarith
            rw [castPathPos_evalPos, hstart_eval, ht]; simp
          | succ k' =>
            dsimp only [f]
            rw [castPathPos_evalPos, hf_eval]
            simp [hl0]
  rw [visitsInOrder_iff] at hvis ⊢
  obtain ⟨pos, hmono, hmem⟩ := hvis
  by_cases hnil : π.links = []
  · have hsimp_eq : π.simplify = π := by
      ext1
      · exact π.simplify_start
      · simp [simplify, hnil]
    rw [hsimp_eq]; exact ⟨pos, hmono, hmem⟩
  · obtain ⟨f, hf_mono, hf_eval⟩ := hgen π.start π.links
    have hlt : ∀ j : Fin m, (pos j).idx < π.links.length := fun j ↦ by
      rcases (pos j).idx_bound with h | ⟨h0, _⟩
      · exact h
      · exact absurd (List.eq_nil_of_length_eq_zero h0) hnil
    refine ⟨fun j ↦ f (pos j).idx (hlt j) (pos j).param (pos j).param_nonneg
        ((pos j).param_le (hlt j)),
      fun i j hij ↦ hf_mono _ _ _ _ _ _ _ _ _ _ ((PathPos.le_iff _ _).1 (hmono i j hij)),
      fun j ↦ ?_⟩
    have hev := hf_eval (pos j).idx (hlt j) (pos j).param (pos j).param_nonneg
      ((pos j).param_le (hlt j))
    have hπ_ev : π.evalPos (pos j) =
        π.start + linksDisplacement (π.links.take (pos j).idx) +
          (pos j).param • (π.links[(pos j).idx]'(hlt j)).dir := by
      rw [evalPos_of_lt (pos j) (hlt j), vertex_eq_add_take]
    change (simpOf π.start π.links).evalPos _ ∈ _
    rw [hev, ← hπ_ev]
    exact hmem j

/-- Every tour `π` can be simplified to a tour with strictly positive link lengths and no more
links (`main.tex:199`). -/
public theorem exists_posLen_tour_of_tour {n : ℕ} {s t : Plane}
    {segs : Fin n → OrientedSegment C} {π : COrientedPath C} (hπ : π.IsTour s t segs) :
    ∃ π' : COrientedPath C, π'.IsTour s t segs ∧ π'.AllLinksPos ∧ π'.length ≤ π.length := by
  rw [isTour_iff] at hπ
  exact ⟨π.simplify, (isTour_iff _ _ _ _).2 ⟨π.simplify_start.trans hπ.1,
    π.simplify_endpoint.trans hπ.2.1, π.simplify_visitsInOrder segs hπ.2.2⟩,
    π.simplify_allLinksPos, π.simplify_length_le⟩

end COrientedPath

/-- A 1-link `C`-oriented path along a segment `e` connecting `p' ∈ e` to `p ∈ e`. -/
public noncomputable def segStepPath {C : OrientationSet} (e : OrientedSegment C) {p' p : Plane}
    (_hp' : p' ∈ e.toSet) (_hp : p ∈ e.toSet) : COrientedPath C :=
  let t' := dot2 e.dir (p' - e.base)
  let t := dot2 e.dir (p - e.base)
  let _ := Classical.propDecidable (t' ≤ t)
  if hle : t' ≤ t then
    { start := p'
      links := [⟨e.dir, t - t', e.dir_mem, sub_nonneg.2 hle⟩]
      adj_ne := fun _ h ↦ by simp at h }
  else
    { start := p'
      links := [⟨-e.dir, t' - t, C.neg_mem e.dir e.dir_mem, by linarith⟩]
      adj_ne := fun _ h ↦ by simp at h }

/-- Specification of `segStepPath`: starts at `p'`, ends at `p`, and has length `1`. -/
public theorem segStepPath_spec {C : OrientationSet} (e : OrientedSegment C) {p' p : Plane}
    (hp' : p' ∈ e.toSet) (hp : p ∈ e.toSet) :
    (segStepPath e hp' hp).start = p' ∧
    (segStepPath e hp' hp).endpoint = p ∧
    (segStepPath e hp' hp).length = 1 := by
  obtain ⟨u', _, rfl⟩ := (e.mem_toSet_iff).1 hp'
  obtain ⟨u, _, rfl⟩ := (e.mem_toSet_iff).1 hp
  unfold segStepPath
  have hu' : dot2 e.dir (e.point u' - e.base) = u' := e.dot2_point_sub u'
  have hu : dot2 e.dir (e.point u - e.base) = u := e.dot2_point_sub u
  dsimp only
  split_ifs with hle
  · refine ⟨rfl, ?_, rfl⟩
    rw [COrientedPath.endpoint_eq_add_displacement]
    simp only [COrientedPath.linksDisplacement_cons, COrientedPath.linksDisplacement_nil, add_zero]
    rw [hu', hu]
    simp only [OrientedSegment.point_eq_add_smul]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · refine ⟨rfl, ?_, rfl⟩
    rw [COrientedPath.endpoint_eq_add_displacement]
    simp only [COrientedPath.linksDisplacement_cons, COrientedPath.linksDisplacement_nil, add_zero]
    rw [hu', hu]
    simp only [OrientedSegment.point_eq_add_smul, smul_neg]
    ext i; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    ring

end Papers.arxiv_2302_06776
