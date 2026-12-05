module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kokorin, Vitaly Aksenov, Alena
   Martsenyuk, "Parallel-batched Interpolation Search Tree", arXiv:2306.13785,
   https://arxiv.org/abs/2306.13785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Papers.arxiv_2306_13785.IST
public import Papers.arxiv_2306_13785.Primitives
public import Papers.arxiv_2306_13785.WorkSpan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Maintained IST Balance, `O(log n)` Height, Parallel Flattening, and `C ≥ 1` Counterexample

This module formalizes the balance invariant, Section 7.2 (`main.tex:705-770`), and the rebuild
threshold analysis (`main.tex:688`) of Kokorin, Aksenov, and Martsenyuk, *Parallel-batched
Interpolation Search Tree* (`arXiv:2306.13785`):

- `IsMaintained H p q`: inductive balance invariant for rational rebuild threshold `C = p / q`
  (`0 < p < q`), proving linear physical space `(q - p) * physSize ≤ (q + p) * liveSize`,
  bounded leaf size, and unconditional `O(log n)` height (`IsMaintained.height_le_log`, strictly
  stronger than the `O(log^2 n)` bound invoked in `main.tex:826, 836`).
- `flattenTimed`: parallel flattening via `2k + 1` key sources and `scanTimed`, proving exact
  correctness `(flattenTimed t).val = t.liveKeys`, `O(physSize)` work, and
  `O((height + 1) * log(physSize + 2))` span (`O(log^3 n)` for height `O(log^2 n)`).
- `counterexample_rebuild_const_ge_one`: constructive proof that for any `C = p / q ≥ 1`
  (including `C = 2` in `main.tex:688`), deleting `N - 1` keys leaves `liveSize = 1` without
  triggering a rebuild while forcing `Ω(N)` flatten work.
-/

namespace Papers.arxiv_2306_13785

public section

/-! ### Maintained Balance Invariant and `O(log n)` Height Bound -/

/-- Maintained balance invariant for an IST with leaf threshold `H` (`3 ≤ H`) and rational rebuild
threshold `C = p / q` (`0 < p < q`, representing `v.Mod_Cnt ≤ (p / q) * v.Init_Subtree_Size`). -/
inductive IsMaintained {K : Type*} [LinearOrder K] (H p q : ℕ) : IST K → Prop where
  | leaf {entries s i m} :
      IsValidIST (.leaf entries s i m) →
      q * m ≤ p * i →
      (IST.leaf entries s i m).physSize ≤ i + m →
      i ≤ (IST.leaf entries s i m).liveSize + m →
      i ≤ H →
      IsMaintained H p q (.leaf entries s i m)
  | node {first rest s i m} :
      IsValidIST (.node first rest s i m) →
      q * m ≤ p * i →
      (IST.node first rest s i m).physSize ≤ i + m →
      i ≤ (IST.node first rest s i m).liveSize + m →
      H < i →
      first.initSize + first.modCnt ≤ 4 * Nat.sqrt i + m →
      first.initSize + first.modCnt < i + m →
      (∀ e ∈ rest, e.2.2.initSize + e.2.2.modCnt ≤ 4 * Nat.sqrt i + m) →
      (∀ e ∈ rest, e.2.2.initSize + e.2.2.modCnt < i + m) →
      IsMaintained H p q first →
      (∀ e ∈ rest, IsMaintained H p q e.2.2) →
      IsMaintained H p q (.node first rest s i m)

/-- Every maintained IST is valid. -/
theorem IsMaintained.valid {K : Type*} [LinearOrder K] {H p q : ℕ} {t : IST K}
    (hm : IsMaintained H p q t) : IsValidIST t := by
  cases hm with
  | leaf hv _ _ _ _ => exact hv
  | node hv _ _ _ _ _ _ _ _ _ _ => exact hv

/-- Every maintained IST satisfies `q * t.modCnt ≤ p * t.initSize`. -/
theorem IsMaintained.modCnt_bound {K : Type*} [LinearOrder K] {H p q : ℕ} {t : IST K}
    (hm : IsMaintained H p q t) : q * t.modCnt ≤ p * t.initSize := by
  cases hm with
  | leaf _ h _ _ _ => exact h
  | node _ h _ _ _ _ _ _ _ _ _ => exact h

/-- Every maintained IST satisfies `t.physSize ≤ t.initSize + t.modCnt`. -/
theorem IsMaintained.physSize_le_init_add_mod {K : Type*} [LinearOrder K] {H p q : ℕ} {t : IST K}
    (hm : IsMaintained H p q t) : t.physSize ≤ t.initSize + t.modCnt := by
  cases hm with
  | leaf _ _ h _ _ => exact h
  | node _ _ h _ _ _ _ _ _ _ _ => exact h

/-- Every maintained IST satisfies `t.initSize ≤ t.liveSize + t.modCnt`. -/
theorem IsMaintained.init_le_live_add_mod {K : Type*} [LinearOrder K] {H p q : ℕ} {t : IST K}
    (hm : IsMaintained H p q t) : t.initSize ≤ t.liveSize + t.modCnt := by
  cases hm with
  | leaf _ _ _ h _ => exact h
  | node _ _ _ h _ _ _ _ _ _ _ => exact h

/-- Linear space bound (`main.tex:447`): for `p < q` (`C < 1`), physical size is linear in live
key count: `(q - p) * t.physSize ≤ (q + p) * t.liveSize`. -/
theorem IsMaintained.physSize_le_linear_liveSize {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hpq : p < q) {t : IST K} (hm : IsMaintained H p q t) :
    (q - p) * t.physSize ≤ (q + p) * t.liveSize := by
  have h1 := hm.modCnt_bound
  have h2 := hm.physSize_le_init_add_mod
  have h3 := hm.init_le_live_add_mod
  have h4 : (q - p) * t.initSize ≤ q * t.liveSize := by
    have hmul : q * t.initSize ≤ q * t.liveSize + q * t.modCnt := by nlinarith
    have hsub : (q - p) * t.initSize + p * t.initSize = q * t.initSize := by
      zify [le_of_lt hpq]; ring
    omega
  have h5 : q * t.physSize ≤ (q + p) * t.initSize := by nlinarith
  have h6 : q * ((q - p) * t.physSize) ≤ q * ((q + p) * t.liveSize) := by
    calc q * ((q - p) * t.physSize)
        = (q - p) * (q * t.physSize) := by ring
      _ ≤ (q - p) * ((q + p) * t.initSize) := Nat.mul_le_mul_left _ h5
      _ = (q + p) * ((q - p) * t.initSize) := by ring
      _ ≤ (q + p) * (q * t.liveSize) := Nat.mul_le_mul_left _ h4
      _ = q * ((q + p) * t.liveSize) := by ring
  exact Nat.le_of_mul_le_mul_left h6 (by omega)

/-- Upper bound on `initSize + modCnt` in terms of `liveSize`: when `p < q`,
`(q - p) * (t.initSize + t.modCnt) ≤ (q + p) * t.liveSize`. -/
theorem IsMaintained.init_add_mod_le_linear_liveSize {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hpq : p < q) {t : IST K} (hm : IsMaintained H p q t) :
    (q - p) * (t.initSize + t.modCnt) ≤ (q + p) * t.liveSize := by
  have h1 := hm.modCnt_bound
  have h3 := hm.init_le_live_add_mod
  have h4 : (q - p) * t.initSize ≤ q * t.liveSize := by
    have hmul : q * t.initSize ≤ q * t.liveSize + q * t.modCnt := by nlinarith
    have hsub : (q - p) * t.initSize + p * t.initSize = q * t.initSize := by
      zify [le_of_lt hpq]; ring
    omega
  have h5 : q * (t.initSize + t.modCnt) ≤ (q + p) * t.initSize := by nlinarith
  have h6 : q * ((q - p) * (t.initSize + t.modCnt)) ≤ q * ((q + p) * t.liveSize) := by
    calc q * ((q - p) * (t.initSize + t.modCnt))
        = (q - p) * (q * (t.initSize + t.modCnt)) := by ring
      _ ≤ (q - p) * ((q + p) * t.initSize) := Nat.mul_le_mul_left _ h5
      _ = (q + p) * ((q - p) * t.initSize) := by ring
      _ ≤ (q + p) * (q * t.liveSize) := Nat.mul_le_mul_left _ h4
      _ = q * ((q + p) * t.liveSize) := by ring
  exact Nat.le_of_mul_le_mul_left h6 (by omega)

/-- Bounded leaf size in a maintained IST: `q * entries.length ≤ (q + p) * H` (hence `< 2 * H`
whenever `p < q`). -/
theorem IsMaintained.leaf_length_le {K : Type*} [LinearOrder K] {H p q : ℕ}
    {entries : List (K × Bool)} {s i m : ℕ}
    (hm : IsMaintained H p q (.leaf entries s i m)) :
    q * entries.length ≤ (q + p) * H := by
  cases hm with
  | leaf _ hmod hphys _ hiH =>
    have hlen : (IST.leaf entries s i m).physSize = entries.length := by
      simp [IST.physSize_eq_length_physKeys, IST.physKeys_leaf]
    rw [hlen] at hphys
    nlinarith

/-- Every ideally balanced IST (`3 ≤ H`) is maintained for any `p, q`. -/
theorem IsIdealIST.isMaintained {K : Type*} [LinearOrder K] {H p q : ℕ} (hH : 3 ≤ H)
    {t : IST K} (hi : IsIdealIST H t) : IsMaintained H p q t := by
  induction hi with
  | @leaf entries s i m hv hall hsH his hm =>
    have hphys : (IST.leaf entries s i m).physSize = s := by
      have heq := IST.liveKeys_eq_physKeys_of_allLive hall
      have hs := hv.sizeMatches.storedSize_eq
      simp only [IST.physSize_eq_length_physKeys, IST.liveSize_eq_length_liveKeys] at hs ⊢
      rw [← heq]; exact hs.symm
    have hlive : (IST.leaf entries s i m).liveSize = s := hv.sizeMatches.storedSize_eq.symm
    exact IsMaintained.leaf hv (by simp [hm]) (by omega) (by omega) (by omega)
  | @node first rest s i m hv hall hs_gt his hm hlen hfirst hmid hrep hif hir ihf ihr =>
    have hhi := IsIdealIST.node hv hall hs_gt his hm hlen hfirst hmid hrep hif hir
    have hphys : (IST.node first rest s i m).physSize = s := by
      have heq := IST.liveKeys_eq_physKeys_of_allLive hall
      have hs := hv.sizeMatches.storedSize_eq
      simp only [IST.physSize_eq_length_physKeys, IST.liveSize_eq_length_liveKeys] at hs ⊢
      rw [← heq]; exact hs.symm
    have hlive : (IST.node first rest s i m).liveSize = s := hv.sizeMatches.storedSize_eq.symm
    have hsq_eq : Nat.sqrt (IST.node first rest s i m).liveSize = Nat.sqrt i := by rw [hlive, his]
    have hcf := hhi.child_liveSize_le hH (c := first) (by simp)
    rw [hsq_eq] at hcf
    have hfi := hif.initSize_eq
    have hfm := hif.modCnt_eq_zero
    refine IsMaintained.node hv (by simp [hm]) (by omega) (by omega) (by omega)
      (by omega) (by omega) ?_ ?_ ihf (fun e he ↦ ihr e he)
    · intro e he
      have hce := hhi.child_liveSize_le hH (c := e.2.2) (by
        simp only [IST.children_node, List.mem_cons, List.mem_map]
        exact Or.inr ⟨e, he, rfl⟩)
      rw [hsq_eq] at hce
      have hei := (hir e he).initSize_eq
      have hem := (hir e he).modCnt_eq_zero
      omega
    · intro e he
      have hce := hhi.child_liveSize_le hH (c := e.2.2) (by
        simp only [IST.children_node, List.mem_cons, List.mem_map]
        exact Or.inr ⟨e, he, rfl⟩)
      have hei := (hir e he).initSize_eq
      have hem := (hir e he).modCnt_eq_zero
      omega

/-- Key halving lemma for maintained ISTs with `p < q`: whenever `i + m ≥ 64 * (p + q)^2`,
every child `c` satisfies `2 * (c.initSize + c.modCnt) ≤ i + m`. -/
private theorem maintained_child_halving {p q i m sc : ℕ} (hpq : p < q)
    (hmod : q * m ≤ p * i) (hchild : sc ≤ 4 * Nat.sqrt i + m)
    (hbig : 64 * (p + q) ^ 2 ≤ i + m) :
    2 * sc ≤ i + m := by
  have hsqrt_ge : 8 * (p + q) ≤ Nat.sqrt (i + m) := Nat.le_sqrt.mpr (by nlinarith)
  have h8sqrt : 8 * (p + q) * Nat.sqrt (i + m) ≤ i + m :=
    le_trans (Nat.mul_le_mul_right (Nat.sqrt (i + m)) hsqrt_ge) (Nat.sqrt_le (i + m))
  have hsqrt_i : Nat.sqrt i ≤ Nat.sqrt (i + m) := Nat.sqrt_le_sqrt (by omega)
  have hpm : (p + q) * m ≤ p * (i + m) := by nlinarith
  have hmul : 2 * (p + q) * sc ≤ (2 * p + 1) * (i + m) := by
    have hstep1 : 2 * (p + q) * sc ≤ 8 * (p + q) * Nat.sqrt i + 2 * (p + q) * m := by nlinarith
    have hstep2 : 8 * (p + q) * Nat.sqrt i ≤ 8 * (p + q) * Nat.sqrt (i + m) :=
      Nat.mul_le_mul_left _ hsqrt_i
    nlinarith
  have hmul2 : (p + q) * (2 * sc) ≤ (p + q) * (i + m) := by nlinarith
  exact Nat.le_of_mul_le_mul_left hmul2 (by omega)

/-- Unconditional height bound for maintained ISTs (`p < q`):
`t.height ≤ Nat.log 2 (t.initSize + t.modCnt) + 64 * (p + q)^2`. -/
theorem IsMaintained.height_le_log_init_add_mod {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hpq : p < q) {t : IST K} (hm : IsMaintained H p q t) :
    t.height ≤ Nat.log 2 (t.initSize + t.modCnt) + 64 * (p + q) ^ 2 := by
  have hstrong : ∀ S (u : IST K), IsMaintained H p q u → u.initSize + u.modCnt = S →
      u.height ≤ if S < 64 * (p + q) ^ 2 then S else
        Nat.log 2 S + 64 * (p + q) ^ 2 := by
    intro S
    induction S using Nat.strong_induction_on with
    | ind S ih =>
      intro u hmu hSu
      cases hmu with
      | leaf _ _ _ _ _ =>
        simp only [IST.height_leaf]
        exact Nat.zero_le _
      | @node first rest s i m hv hmod hphys hlive hiH hfc hfs hrc hrs hmf hmr =>
        have hS_eq : i + m = S := hSu
        by_cases hsmall : S < 64 * (p + q) ^ 2
        · simp only [hsmall, ↓reduceIte]
          have hcf_lt : first.initSize + first.modCnt < S := by omega
          have ihf := ih _ hcf_lt first hmf rfl
          have hf_h : first.height ≤ S - 1 := by
            have h1 : first.initSize + first.modCnt < 64 * (p + q) ^ 2 := by omega
            simp only [h1, ↓reduceIte] at ihf; omega
          have hr_h : ∀ e ∈ rest, e.2.2.height ≤ S - 1 := by
            intro e he
            have hce_lt : e.2.2.initSize + e.2.2.modCnt < S := by have := hrs e he; omega
            have ihe := ih _ hce_lt e.2.2 (hmr e he) rfl
            have h1 : e.2.2.initSize + e.2.2.modCnt < 64 * (p + q) ^ 2 := by omega
            simp only [h1, ↓reduceIte] at ihe; omega
          have hnode_le := IST.height_node_le first rest s i m (S - 1) hf_h hr_h
          omega
        · simp only [hsmall, ↓reduceIte]
          have hbig : 64 * (p + q) ^ 2 ≤ i + m := by omega
          have hK_pos : 64 ≤ 64 * (p + q) ^ 2 := by
            have : 1 ≤ (p + q) ^ 2 := by nlinarith
            nlinarith
          have hchild_h : ∀ c : IST K, IsMaintained H p q c →
              c.initSize + c.modCnt ≤ 4 * Nat.sqrt i + m →
              c.initSize + c.modCnt < i + m →
              c.height + 1 ≤ Nat.log 2 S + 64 * (p + q) ^ 2 := by
            intro c hmc hc_le hc_lt
            have hhalf := maintained_child_halving hpq hmod hc_le hbig
            have ihc := ih _ (by omega : c.initSize + c.modCnt < S) c hmc rfl
            by_cases hcs : c.initSize + c.modCnt < 64 * (p + q) ^ 2
            · simp only [hcs, ↓reduceIte] at ihc
              have hlog_pos : 1 ≤ Nat.log 2 S :=
                Nat.le_log_of_pow_le (by omega) (by omega)
              omega
            · simp only [hcs, ↓reduceIte] at ihc
              have hc_pos : 1 ≤ c.initSize + c.modCnt := by omega
              have hlog_lt : Nat.log 2 (c.initSize + c.modCnt) + 1 ≤ Nat.log 2 S := by
                have h2le : 2 * (c.initSize + c.modCnt) ≤ S := by omega
                have h1 := Nat.log_mono_right (b := 2) h2le
                rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)] at h1
                exact h1
              omega
          have hf_b := hchild_h first hmf hfc hfs
          have hr_b : ∀ e ∈ rest, e.2.2.height ≤ Nat.log 2 S + 64 * (p + q) ^ 2 - 1 := by
            intro e he
            have h1 := hchild_h e.2.2 (hmr e he) (hrc e he) (hrs e he)
            omega
          have hnode_le := IST.height_node_le first rest s i m
            (Nat.log 2 S + 64 * (p + q) ^ 2 - 1) (by omega) hr_b
          omega
  have hres := hstrong (t.initSize + t.modCnt) t hm rfl
  split_ifs at hres with h
  · omega
  · exact hres

/-- Unconditional `O(log n)` height bound in live key count `n = t.liveSize` for maintained ISTs
with `p < q` (strictly stronger than the `O(log^2 n)` bound quoted in `main.tex:826, 836`). -/
theorem IsMaintained.height_le_log {K : Type*} [LinearOrder K] {H p q : ℕ}
    (hpq : p < q) {t : IST K} (hm : IsMaintained H p q t) :
    t.height ≤ Nat.log 2 ((q + p) * t.liveSize) + 64 * (p + q) ^ 2 := by
  have h1 := hm.height_le_log_init_add_mod hpq
  have h2 := hm.init_add_mod_le_linear_liveSize hpq
  have h3 : t.initSize + t.modCnt ≤ (q + p) * t.liveSize := by
    have : 1 ≤ q - p := by omega
    nlinarith
  have hlog := Nat.log_mono_right (b := 2) h3
  omega

/-! ### Parallel Flattening (Section 7.2, `main.tex:705-770`) -/

/-- Interleaved `2k + 1` key-source sizes for a non-leaf node (`main.tex:718-739`):
`[C[0].Size, Exists[0] ? 1 : 0, C[1].Size, ..., Exists[k - 1] ? 1 : 0, C[k].Size]`. -/
def flattenSourceSizes {K : Type*} (first : IST K) (rest : List (K × Bool × IST K)) : List ℕ :=
  first.storedSize :: rest.flatMap fun e ↦ [if e.2.1 then 1 else 0, e.2.2.storedSize]

/-- Length of `flattenSourceSizes` is `2 * rest.length + 1` (`main.tex:718`). -/
theorem flattenSourceSizes_length {K : Type*} (first : IST K) (rest : List (K × Bool × IST K)) :
    (flattenSourceSizes first rest).length = 2 * rest.length + 1 := by
  unfold flattenSourceSizes
  simp only [List.length_cons]
  suffices h : (rest.flatMap fun e ↦ [if e.2.1 then 1 else 0, e.2.2.storedSize]).length =
      2 * rest.length by omega
  induction rest with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
    omega

/-- Parallel `Flatten` (`main.tex:705-770`):
- At a leaf, filters live entries via `filterTimed`.
- At a non-leaf node, computes `sizes` (`2k + 1` sources), runs `scanTimed sizes` to obtain
  target write positions, and recursively flattens all `k + 1` children in parallel. -/
def flattenTimed {K : Type*} (t : IST K) : Timed (List K) :=
  match t with
  | .leaf entries _ _ _ =>
    (filterTimed entries Prod.snd).mapSteps (fun l ↦ l.map Prod.fst) 1
  | .node first rest _ _ _ =>
    let sizes := flattenSourceSizes first rest
    let scanT := scanTimed sizes
    let flatFirst := flattenTimed first
    let flatRest : List (Timed (List K)) :=
      rest.attach.map fun ⟨e, he⟩ ↦
        let _ := sizeOf_child_lt_node first rest 0 0 0 he
        let fc := flattenTimed e.2.2
        ⟨(if e.2.1 then [e.1] else []) ++ fc.val, fc.dag⟩
    let parChildren : Timed (List K) :=
      ⟨flatFirst.val ++ (flatRest.map Timed.val).flatten,
        .par flatFirst.dag (ForkJoin.pforList (flatRest.map Timed.dag))⟩
    ⟨parChildren.val, .seq scanT.dag parChildren.dag⟩
termination_by sizeOf t
decreasing_by
  · exact sizeOf_first_lt_node first rest _ _ _
  · exact sizeOf_child_lt_node first rest _ _ _ he

private theorem map_attach_eq {α β : Type*} (l : List α) (f : α → β) :
    l.attach.map (fun x ↦ f x.1) = l.map f := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp [List.attach_cons, List.map_map, Function.comp_def, ih]

private theorem flatMap_attach_eq {α β : Type*} (l : List α) (f : α → List β) :
    l.attach.flatMap (fun x ↦ f x.1) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp [List.attach_cons, List.flatMap_cons, List.flatMap_map, ih]

/-- Exact functional correctness of `flattenTimed`: returns `t.liveKeys` (`main.tex:691`). -/
theorem flattenTimed_val {K : Type*} (t : IST K) :
    (flattenTimed t).val = t.liveKeys := by
  induction t using IST.induction with
  | hleaf entries s i m =>
    unfold flattenTimed
    simp only [Timed.mapSteps_val, filterTimed_val, IST.liveKeys_leaf]
  | hnode first rest s i m ihf ihr =>
    conv_lhs => unfold flattenTimed
    dsimp only
    rw [IST.liveKeys_node, ihf]
    congr 1
    rw [List.flatten_eq_flatMap]
    simp only [List.map_map, List.flatMap_map]
    change (rest.attach.flatMap fun x ↦
        (if x.1.2.1 then [x.1.1] else []) ++ (flattenTimed x.1.2.2).val) =
      rest.flatMap fun e ↦ (if e.2.1 then [e.1] else []) ++ e.2.2.liveKeys
    rw [flatMap_attach_eq rest (fun e ↦ (if e.2.1 then [e.1] else []) ++ (flattenTimed e.2.2).val)]
    refine List.flatMap_congr fun e he ↦ ?_
    rw [ihr e he]

/-- Work bound for `flattenTimed`: `O(t.physSize + 1)` (`main.tex:822`) on any IST with
`NonEmptyRep` (in particular, any valid IST). -/
theorem work_flattenTimed_le {K : Type*} {t : IST K} (hne : t.NonEmptyRep) :
    (flattenTimed t).dag.work ≤ 32 * t.physSize + 6 := by
  induction t using IST.induction with
  | hleaf entries s i m =>
    unfold flattenTimed
    simp only [Timed.mapSteps_dag, ForkJoin.work_seq,
      ForkJoin.work_steps, IST.physSize_eq_length_physKeys, IST.physKeys_leaf,
      List.length_map]
    have hwf := work_filterTimed_le entries Prod.snd
    omega
  | hnode first rest s i m ihf ihr =>
    cases hne with
    | node hrest_ne hnef hner =>
      have hk_pos : 1 ≤ rest.length := List.length_pos_of_ne_nil hrest_ne
      conv_lhs => unfold flattenTimed
      simp only [ForkJoin.work_seq, ForkJoin.work_par]
      have hscan := work_scanTimed_le (flattenSourceSizes first rest)
      rw [flattenSourceSizes_length] at hscan
      have hmap_eq :
          (List.map Timed.dag
            (rest.attach.map fun x ↦
              { val := (if x.1.2.1 then [x.1.1] else []) ++ (flattenTimed x.1.2.2).val
                dag := (flattenTimed x.1.2.2).dag })) =
          rest.map fun e ↦ (flattenTimed e.2.2).dag := by
        rw [List.map_map]
        exact map_attach_eq rest fun e ↦ (flattenTimed e.2.2).dag
      have hpfor := ForkJoin.work_pforList_le (rest.map fun e ↦ (flattenTimed e.2.2).dag)
      rw [List.length_map] at hpfor
      have hsum_le : ((rest.map fun e ↦ (flattenTimed e.2.2).dag).map ForkJoin.work).sum ≤
          32 * (rest.map fun e ↦ e.2.2.physSize).sum + 6 * rest.length := by
        clear hscan hpfor hmap_eq hk_pos hrest_ne
        induction rest with
        | nil => simp
        | cons hd tl ihtl =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := ihr hd List.mem_cons_self (hner hd List.mem_cons_self)
          have h2 := ihtl (fun e he ↦ ihr e (List.mem_cons_of_mem _ he))
            (fun e he ↦ hner e (List.mem_cons_of_mem _ he))
          omega
      have hwf := ihf hnef
      have hps := IST.physSize_node first rest s i m
      rw [hmap_eq]
      omega

private theorem clog_two_mul_le (n : ℕ) : Nat.clog 2 (2 * n) ≤ Nat.clog 2 n + 1 := by
  refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
  rw [pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_right 2 (Nat.le_pow_clog (by decide : 1 < 2) n)

/-- Span bound for `flattenTimed`: `O((t.height + 1) * log(t.physSize + 2))` (`main.tex:827`).
When `t.height = O(log^2 n)`, this gives `O(log^3 n)` span (Theorem 1). -/
theorem span_flattenTimed_le {K : Type*} (t : IST K) :
    (flattenTimed t).dag.span ≤ (t.height + 1) * (10 * Nat.clog 2 (t.physSize + 2) + 12) := by
  induction t using IST.induction with
  | hleaf entries s i m =>
    unfold flattenTimed
    simp only [Timed.mapSteps_dag, ForkJoin.span_seq,
      ForkJoin.span_steps, IST.height_leaf, IST.physSize_eq_length_physKeys,
      IST.physKeys_leaf, List.length_map]
    have hsf := span_filterTimed_le entries Prod.snd
    have hclog : Nat.clog 2 entries.length ≤ Nat.clog 2 (entries.length + 2) :=
      Nat.clog_mono_right 2 (by omega)
    omega
  | hnode first rest s i m ihf ihr =>
    set N := (IST.node first rest s i m).physSize
    set H := (IST.node first rest s i m).height
    set L := 10 * Nat.clog 2 (N + 2) + 12
    conv_lhs => unfold flattenTimed
    simp only [ForkJoin.span_seq, ForkJoin.span_par]
    have hps := IST.physSize_node first rest s i m
    have hscan := span_scanTimed_le (flattenSourceSizes first rest)
    rw [flattenSourceSizes_length] at hscan
    have hclog_2k : Nat.clog 2 (2 * rest.length + 1) ≤ Nat.clog 2 (N + 2) + 1 :=
      le_trans (Nat.clog_mono_right 2 (by omega : 2 * rest.length + 1 ≤ 2 * (N + 2)))
        (clog_two_mul_le (N + 2))
    have hclog_k : Nat.clog 2 rest.length ≤ Nat.clog 2 (N + 2) :=
      Nat.clog_mono_right 2 (by omega)
    have hmap_eq :
        (List.map Timed.dag
          (rest.attach.map fun x ↦
            { val := (if x.1.2.1 then [x.1.1] else []) ++ (flattenTimed x.1.2.2).val
              dag := (flattenTimed x.1.2.2).dag })) =
        rest.map fun e ↦ (flattenTimed e.2.2).dag := by
      rw [List.map_map]
      exact map_attach_eq rest fun e ↦ (flattenTimed e.2.2).dag
    have hf_span : (flattenTimed first).dag.span ≤ H * L := by
      have hh : first.height < H := IST.height_child_lt (by simp)
      have hcl : Nat.clog 2 (first.physSize + 2) ≤ Nat.clog 2 (N + 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hL : 10 * Nat.clog 2 (first.physSize + 2) + 12 ≤ L := by omega
      calc (flattenTimed first).dag.span
          ≤ (first.height + 1) * (10 * Nat.clog 2 (first.physSize + 2) + 12) := ihf
        _ ≤ H * L := Nat.mul_le_mul (by omega) hL
    have hr_span_each : ∀ d ∈ rest.map (fun e ↦ (flattenTimed e.2.2).dag), d.span ≤ H * L := by
      intro d hd
      rcases List.mem_map.mp hd with ⟨e, he, rfl⟩
      have hh : e.2.2.height < H := IST.height_child_lt (by
        simp only [IST.children_node, List.mem_cons, List.mem_map]
        exact Or.inr ⟨e, he, rfl⟩)
      have hce_le : e.2.2.physSize ≤ N := by
        have hsum : e.2.2.physSize ≤ (rest.map fun e' ↦ e'.2.2.physSize).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩)
        omega
      have hcl : Nat.clog 2 (e.2.2.physSize + 2) ≤ Nat.clog 2 (N + 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hL : 10 * Nat.clog 2 (e.2.2.physSize + 2) + 12 ≤ L := by omega
      exact le_trans (ihr e he) (Nat.mul_le_mul (by omega) hL)
    have hH_pos : 1 ≤ H := by
      have : first.height < H := IST.height_child_lt (by simp)
      omega
    have hHL_pos : 1 ≤ H * L := Nat.mul_pos hH_pos (by omega)
    have hpfor := ForkJoin.span_pforList_le_of_forall (B := H * L) hHL_pos
      (rest.map fun e ↦ (flattenTimed e.2.2).dag) hr_span_each
    rw [List.length_map] at hpfor
    rw [hmap_eq]
    have hpar_le : max (flattenTimed first).dag.span
        (ForkJoin.pforList (rest.map fun e ↦ (flattenTimed e.2.2).dag)).span ≤
        H * L + 2 * Nat.clog 2 rest.length := by omega
    have hloc_le : (scanTimed (flattenSourceSizes first rest)).dag.span +
        2 * Nat.clog 2 rest.length + 2 ≤ L := by omega
    nlinarith

/-! ### Counterexample for Rebuild Constant `C ≥ 1` (`main.tex:688`) -/

/-- Counterexample showing why `C ≥ 1` (e.g., `C = 2` suggested at `main.tex:688`) violates
`O(n)` flatten work in live key count `n` (Theorem 1, `main.tex:822`):
for any `q ≤ p` (`C = p / q ≥ 1`) and any proposed linear constant `A`, there exists a valid IST
satisfying the rebuild threshold `q * v.modCnt ≤ p * v.initSize` at every node with only `n = 1`
live key, yet `(flattenTimed t).dag.work > A * (t.liveSize + 1)`. -/
theorem counterexample_rebuild_const_ge_one {p q : ℕ} (hqp : q ≤ p) (A : ℕ) :
    ∃ t : IST ℕ,
      IsValidIST t ∧
      q * t.modCnt ≤ p * t.initSize ∧
      t.liveSize = 1 ∧
      A * (t.liveSize + 1) < (flattenTimed t).dag.work := by
  set N := 2 * A + 2
  let entries : List (ℕ × Bool) := (0, true) :: (List.range N).map fun i ↦ (i + 1, false)
  let t : IST ℕ := .leaf entries 1 (N + 1) N
  have hlive : t.liveKeys = [0] := by
    simp only [t, entries, IST.liveKeys_leaf, List.filter_cons, ↓reduceIte, List.map_cons]
    have hnil : ((List.range N).map fun i ↦ (i + 1, false)).filter Prod.snd = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      simp
    rw [hnil]; rfl
  have hlive_sz : t.liveSize = 1 := by
    simp [IST.liveSize_eq_length_liveKeys, hlive]
  refine ⟨t, ?_, ?_, hlive_sz, ?_⟩
  · have hphys : t.physKeys = 0 :: (List.range N).map (· + 1) := by
      simp [t, entries, IST.physKeys_leaf, List.map_map, Function.comp_def]
    have hpw : t.physKeys.Pairwise (· < ·) := by
      rw [hphys, List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro y hy
        rcases List.mem_map.mp hy with ⟨i, _, rfl⟩; omega
      · rw [List.pairwise_map]
        exact List.pairwise_lt_range.imp fun h ↦ by omega
    exact ⟨hpw, IST.SizeMatches.leaf hlive_sz.symm, IST.NonEmptyRep.leaf⟩
  · simp only [t, IST.modCnt_leaf, IST.initSize_leaf]
    nlinarith
  · rw [hlive_sz]
    have hlen : entries.length = N + 1 := by simp [entries]
    have hw_ge : entries.length ≤ (flattenTimed t).dag.work := by
      have h1 := work_filterTimed_ge entries Prod.snd
      unfold flattenTimed
      simp only [Timed.mapSteps_dag, ForkJoin.work_seq,
        ForkJoin.work_steps]
      omega
    omega

end

end Papers.arxiv_2306_13785
