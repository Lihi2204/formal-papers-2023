module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Arseny M. Shur, Stefan
   Zorcic, "Power-free complementary binary morphisms", arXiv:2310.15064,
   https://arxiv.org/abs/2310.15064v3, DOI: https://doi.org/10.1016/j.jcta.2024.105910. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15064.Defs

/-!
# Combinatorial Lemmas on Truncated Thue–Morse Morphisms

This module formalizes Section 2.1 (Lemmas `l:blocks`–`l:periods`) of Shallit, Shur, and Zorcic,
*Power-free complementary binary morphisms* (`arXiv:2310.15064`), inside
`namespace Papers.arxiv_2310_15064` under standard Lean axioms:

1. `IsNBlock` ($n$-blocks $\mu^n(a)$), `IsKPrefix` ($k$-prefixes $h_k(0), h_k(1)$), and bridge
   identities relating `tmMorph.pow n`, `List.infPrefix TauCeti.thueMorse`, and
   `List.infSlice TauCeti.thueMorse`.
2. `block_occurrences_tm_pow_ne` and `block_occurrences_tm_pow_eq` (Lemma `l:blocks`):
   exact positions of $n$-blocks in $\mu^n(a\overline{a})$ and $\mu^n(aa)$ for $n \ge 1$.
3. `kPrefix_intersection_ge` and `kPrefix_intersection_eq_iff` (Lemma `l:intersection`):
   for $k \ge 1$, any word $u$ of length $|u| > k$ starting and ending with a $k$-prefix satisfies
   $2|u| \ge 3k$, with equality attained if and only if $k = 2^n$ for some $n \ge 1$ (note that
   $k = 1 = 2^0$ cannot attain $2|u| = 3$ since $|u|$ is an integer).
4. `not_internal_kPrefix_concat` (Lemma `l:nointernal`):
   when $k$ is not a power of $2$, the concatenation of two $k$-prefixes contains no $k$-prefix as
   an internal factor.
5. `tm_factor_period_length_le` (Lemma `l:periods`(a)) and `kPrefix_proper_period_bound`
   (Lemma `l:periods`(b)(i)–(iii)): length bounds on periodic factors of $\mathbf{t}$ and proper
   periods of $k$-prefixes.
-/

public section

namespace Papers.arxiv_2310_15064

open PaperLib

/-! ### 1. Block and Prefix Predicates and `tmMorph` Power Bridges -/

section BlocksAndPrefixes

lemma tmMorph_expand_bitCompl (w : List Bool) :
    tmMorph.expand w.bitCompl = (tmMorph.expand w).bitCompl := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.bitCompl_cons, WordMorphism.expand_cons, WordMorphism.expand_cons,
      tmMorph_mapLetter, tmMorph_mapLetter, ih]
    simp [List.bitCompl_def]

lemma tmMorph_pow_expand_bitCompl (n : ℕ) (w : List Bool) :
    (tmMorph.pow n).expand w.bitCompl = ((tmMorph.pow n).expand w).bitCompl := by
  induction n with
  | zero => simp [WordMorphism.pow_zero]
  | succ n ih =>
    rw [WordMorphism.pow_succ, WordMorphism.expand_comp, WordMorphism.expand_comp, ih,
      tmMorph_expand_bitCompl]

lemma tmMorph_pow_mapLetter_not (n : ℕ) (b : Bool) :
    (tmMorph.pow n).mapLetter (!b) = ((tmMorph.pow n).mapLetter b).bitCompl := by
  rw [← WordMorphism.expand_singleton, ← WordMorphism.expand_singleton]
  have hsing : [!b] = [b].bitCompl := by simp [List.bitCompl_def]
  rw [hsing, tmMorph_pow_expand_bitCompl]

lemma isComplementary_tmMorph_pow (n : ℕ) : IsComplementary (tmMorph.pow n) := by
  rw [isComplementary_iff]
  exact tmMorph_pow_mapLetter_not n false

lemma tmMorph_pow_succ_mapLetter (n : ℕ) (b : Bool) :
    (tmMorph.pow (n + 1)).mapLetter b =
      (tmMorph.pow n).mapLetter b ++ (tmMorph.pow n).mapLetter (!b) := by
  rw [WordMorphism.mapLetter_pow_succ_right, tmMorph_mapLetter, WordMorphism.expand_cons,
    WordMorphism.expand_singleton]

@[simp] lemma length_tmMorph_pow_mapLetter (n : ℕ) (b : Bool) :
    ((tmMorph.pow n).mapLetter b).length = 2 ^ n := by
  induction n generalizing b with
  | zero => simp [WordMorphism.pow_zero]
  | succ n ih =>
    rw [tmMorph_pow_succ_mapLetter, List.length_append, ih b, ih (!b), pow_succ, mul_two]

lemma isUniformMorphism_tmMorph_pow (n : ℕ) : IsUniformMorphism (2 ^ n) (tmMorph.pow n) :=
  fun b ↦ length_tmMorph_pow_mapLetter n b

@[simp] lemma length_tmMorph_pow_expand (n : ℕ) (w : List Bool) :
    ((tmMorph.pow n).expand w).length = 2 ^ n * w.length :=
  (isUniformMorphism_tmMorph_pow n).length_expand w

lemma tmMorph_pow_mapLetter_false_eq_thueMorsePrefixWord (n : ℕ) :
    (tmMorph.pow n).mapLetter false = ThueMorse.thueMorsePrefixWord n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tmMorph_pow_succ_mapLetter, tmMorph_pow_mapLetter_not, ih,
      ThueMorse.thueMorsePrefixWord_succ, List.bitCompl_def]

lemma tmMorph_pow_mapLetter_false (n : ℕ) :
    (tmMorph.pow n).mapLetter false = List.infPrefix TauCeti.thueMorse (2 ^ n) := by
  rw [tmMorph_pow_mapLetter_false_eq_thueMorsePrefixWord,
    ThueMorse.thueMorsePrefixWord_eq_infPrefix]

lemma tmMorph_pow_mapLetter_true (n : ℕ) :
    (tmMorph.pow n).mapLetter true = (List.infPrefix TauCeti.thueMorse (2 ^ n)).bitCompl := by
  rw [← Bool.not_false, tmMorph_pow_mapLetter_not, tmMorph_pow_mapLetter_false]

lemma tmMorph_pow_mapLetter_eq_infPrefix (n : ℕ) (b : Bool) :
    (tmMorph.pow n).mapLetter b =
      if b then (List.infPrefix TauCeti.thueMorse (2 ^ n)).bitCompl
      else List.infPrefix TauCeti.thueMorse (2 ^ n) := by
  cases b
  · simpa using tmMorph_pow_mapLetter_false n
  · simpa using tmMorph_pow_mapLetter_true n

lemma getElem_tmMorph_pow_mapLetter (n : ℕ) (b : Bool) {r : ℕ}
    (hr : r < ((tmMorph.pow n).mapLetter b).length) :
    ((tmMorph.pow n).mapLetter b)[r] = xor b (TauCeti.thueMorse r) := by
  have hr' : r < 2 ^ n := by simpa using hr
  cases b
  · simp [tmMorph_pow_mapLetter_false, List.getElem_infPrefix]
  · simp [tmMorph_pow_mapLetter_true, List.bitCompl_def, List.getElem_infPrefix]

lemma infSlice_thueMorse_mul_two_pow (m n : ℕ) :
    List.infSlice TauCeti.thueMorse (m * 2 ^ n) (2 ^ n) =
      (tmMorph.pow n).mapLetter (TauCeti.thueMorse m) := by
  refine List.ext_getElem (by simp) fun r hr₁ hr₂ ↦ ?_
  have hr : r < 2 ^ n := by simpa using hr₁
  rw [List.getElem_infSlice, getElem_tmMorph_pow_mapLetter n _ hr₂,
    ThueMorse.thueMorse_mul_two_pow_add hr]

lemma infSlice_thueMorse_two_pow_mul (n q : ℕ) :
    List.infSlice TauCeti.thueMorse (2 ^ n * q) (2 ^ n) =
      (tmMorph.pow n).mapLetter (TauCeti.thueMorse q) := by
  rw [mul_comm, infSlice_thueMorse_mul_two_pow]

lemma infSlice_thueMorse_mul_two_pow_mul (m k n : ℕ) :
    List.infSlice TauCeti.thueMorse (m * 2 ^ n) (k * 2 ^ n) =
      (tmMorph.pow n).expand (List.infSlice TauCeti.thueMorse m k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, List.infSlice_add, List.infSlice_succ, WordMorphism.expand_append,
      WordMorphism.expand_singleton, ih, ← Nat.add_mul, infSlice_thueMorse_mul_two_pow]

lemma infPrefix_thueMorse_mul_two_pow (k n : ℕ) :
    List.infPrefix TauCeti.thueMorse (k * 2 ^ n) =
      (tmMorph.pow n).expand (List.infPrefix TauCeti.thueMorse k) := by
  simpa using infSlice_thueMorse_mul_two_pow_mul 0 k n

lemma tmMorph_pow_mapLetter_inj (n : ℕ) : Function.Injective (tmMorph.pow n).mapLetter := by
  intro a b hab
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have ha : 0 < ((tmMorph.pow n).mapLetter a).length := by simp [hpos]
  have hb : 0 < ((tmMorph.pow n).mapLetter b).length := by simp [hpos]
  have h0 := congrArg (fun l ↦ l[0]?) hab
  rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb,
    getElem_tmMorph_pow_mapLetter n a ha, getElem_tmMorph_pow_mapLetter n b hb,
    TauCeti.thueMorse_zero] at h0
  cases a <;> cases b <;> simp_all

/-- An `n`-block is a word of the form `μ^n(c)` (`(tmMorph.pow n).mapLetter c`) for `c : Bool`. -/
def IsNBlock (n : ℕ) (u : List Bool) : Prop :=
  ∃ c : Bool, u = (tmMorph.pow n).mapLetter c

lemma isNBlock_def (n : ℕ) (u : List Bool) :
    IsNBlock n u = ∃ c : Bool, u = (tmMorph.pow n).mapLetter c := by
  unfold IsNBlock; rfl

@[simp] lemma isNBlock_iff {n : ℕ} {u : List Bool} :
    IsNBlock n u ↔ ∃ c : Bool, u = (tmMorph.pow n).mapLetter c := by
  rw [isNBlock_def]

lemma isNBlock_tmMorph_pow_mapLetter (n : ℕ) (c : Bool) :
    IsNBlock n ((tmMorph.pow n).mapLetter c) :=
  isNBlock_iff.mpr ⟨c, rfl⟩

lemma IsNBlock.length_eq {n : ℕ} {u : List Bool} (hu : IsNBlock n u) : u.length = 2 ^ n := by
  rcases isNBlock_iff.mp hu with ⟨c, rfl⟩
  exact length_tmMorph_pow_mapLetter n c

lemma IsNBlock.bitCompl {n : ℕ} {u : List Bool} (hu : IsNBlock n u) : IsNBlock n u.bitCompl := by
  rcases isNBlock_iff.mp hu with ⟨c, rfl⟩
  exact isNBlock_iff.mpr ⟨!c, (tmMorph_pow_mapLetter_not n c).symm⟩

/-- A `k`-prefix is `h_k(0)` or `h_k(1)`, equivalently `t[0..k-1]` or its bitwise complement. -/
def IsKPrefix (k : ℕ) (u : List Bool) : Prop :=
  u = (truncTM k).mapLetter false ∨ u = (truncTM k).mapLetter true

lemma isKPrefix_def (k : ℕ) (u : List Bool) :
    IsKPrefix k u = (u = (truncTM k).mapLetter false ∨ u = (truncTM k).mapLetter true) := by
  unfold IsKPrefix; rfl

@[simp] lemma isKPrefix_iff {k : ℕ} {u : List Bool} :
    IsKPrefix k u ↔ u = (truncTM k).mapLetter false ∨ u = (truncTM k).mapLetter true := by
  rw [isKPrefix_def]

lemma truncTM_mapLetter_false (k : ℕ) :
    (truncTM k).mapLetter false = List.infPrefix TauCeti.thueMorse k := rfl

lemma truncTM_mapLetter_true (k : ℕ) :
    (truncTM k).mapLetter true = (List.infPrefix TauCeti.thueMorse k).bitCompl := rfl

lemma truncTM_two_pow_eq_tmMorph_pow (n : ℕ) : truncTM (2 ^ n) = tmMorph.pow n := by
  apply WordMorphism.ext
  funext b
  cases b
  · rw [truncTM_mapLetter_false, tmMorph_pow_mapLetter_false]
  · rw [truncTM_mapLetter_true, tmMorph_pow_mapLetter_true]

lemma isKPrefix_iff_infPrefix {k : ℕ} {u : List Bool} :
    IsKPrefix k u ↔
      u = List.infPrefix TauCeti.thueMorse k ∨
        u = (List.infPrefix TauCeti.thueMorse k).bitCompl := by
  rw [isKPrefix_iff, truncTM_mapLetter_false, truncTM_mapLetter_true]

lemma IsKPrefix.length_eq {k : ℕ} {u : List Bool} (hu : IsKPrefix k u) : u.length = k := by
  rcases isKPrefix_iff_infPrefix.mp hu with rfl | rfl <;> simp [List.length_bitCompl]

lemma IsKPrefix.bitCompl {k : ℕ} {u : List Bool} (hu : IsKPrefix k u) :
    IsKPrefix k u.bitCompl := by
  rcases isKPrefix_iff_infPrefix.mp hu with rfl | rfl
  · exact isKPrefix_iff_infPrefix.mpr (Or.inr rfl)
  · exact isKPrefix_iff_infPrefix.mpr (Or.inl (List.bitCompl_bitCompl _))

lemma IsKPrefix.take {k m : ℕ} {u : List Bool} (hu : IsKPrefix k u) (hm : m ≤ k) :
    IsKPrefix m (u.take m) := by
  rcases isKPrefix_iff_infPrefix.mp hu with rfl | rfl
  · exact isKPrefix_iff_infPrefix.mpr (Or.inl (by simp [List.infPrefix_take, hm]))
  · refine isKPrefix_iff_infPrefix.mpr (Or.inr ?_)
    rw [List.bitCompl_def, ← List.map_take, List.infPrefix_take, Nat.min_eq_left hm,
      ← List.bitCompl_def]

lemma IsKPrefix.getElem_eq_iff {k : ℕ} {u : List Bool} (hu : IsKPrefix k u) {i j : ℕ}
    (hi : i < k) (hj : j < k) :
    u[i]'(hu.length_eq ▸ hi) = u[j]'(hu.length_eq ▸ hj) ↔
      TauCeti.thueMorse i = TauCeti.thueMorse j := by
  rcases isKPrefix_iff_infPrefix.mp hu with rfl | rfl
  · simp [List.getElem_infPrefix]
  · simp [List.bitCompl_def, List.getElem_infPrefix]

lemma isKPrefix_two_pow_iff_isNBlock (n : ℕ) (u : List Bool) :
    IsKPrefix (2 ^ n) u ↔ IsNBlock n u := by
  rw [isKPrefix_iff_infPrefix, isNBlock_iff, ← tmMorph_pow_mapLetter_true,
    ← tmMorph_pow_mapLetter_false]
  exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨false, h0⟩) (fun h1 ↦ ⟨true, h1⟩),
    fun ⟨c, hc⟩ ↦ by cases c <;> [exact Or.inl hc; exact Or.inr hc]⟩

lemma isKPrefix_prefix_tmMorph_pow {n k : ℕ} {u : List Bool} (hu : IsKPrefix k u)
    (hk : k ≤ 2 ^ n) : ∃ a : Bool, u <+: (tmMorph.pow n).mapLetter a := by
  rcases isKPrefix_iff_infPrefix.mp hu with rfl | rfl
  · refine ⟨false, ?_⟩
    rw [tmMorph_pow_mapLetter_false]
    exact List.infPrefix_prefix_of_le hk
  · refine ⟨true, ?_⟩
    rw [tmMorph_pow_mapLetter_true, List.bitCompl_def, List.bitCompl_def]
    exact (List.infPrefix_prefix_of_le hk).map _

end BlocksAndPrefixes

/-! ### 2. Lemma `l:blocks`: Occurrences of `n`-Blocks in `μ^n(aā)` and `μ^n(aa)` -/

section LemmaBlocks

private lemma tmMorph_expand_injective : Function.Injective tmMorph.expand := by
  intro x y hxy
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b y => simp [WordMorphism.expand_cons] at hxy
  | cons a x ih =>
    cases y with
    | nil => simp [WordMorphism.expand_cons] at hxy
    | cons b y =>
      simp only [WordMorphism.expand_cons, tmMorph_mapLetter, List.cons_append,
        List.nil_append, List.cons.injEq] at hxy
      rcases hxy with ⟨rfl, _, htail⟩
      exact congrArg (a :: ·) (ih htail)

private lemma drop_tmMorph_expand (w : List Bool) (j : ℕ) :
    (tmMorph.expand w).drop (2 * j) = tmMorph.expand (w.drop j) := by
  induction j generalizing w with
  | zero => simp
  | succ j ih =>
    cases w with
    | nil => simp
    | cons b w =>
      rw [Nat.mul_succ, show 2 * j + 2 = 2 + 2 * j by omega, ← List.drop_drop,
        WordMorphism.expand_cons, tmMorph_mapLetter]
      simpa using ih w

private lemma take_tmMorph_expand (w : List Bool) (m : ℕ) :
    (tmMorph.expand w).take (2 * m) = tmMorph.expand (w.take m) := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    cases w with
    | nil => simp
    | cons b w =>
      rw [Nat.mul_succ, show 2 * m + 2 = (2 * m + 1) + 1 by omega, WordMorphism.expand_cons,
        tmMorph_mapLetter]
      simp [List.take_succ_cons, ih w]

private lemma getElem_tmMorph_expand_even (w : List Bool) {j : ℕ} (hj : j < w.length) :
    (tmMorph.expand w)[2 * j]'(by rw [isUniformMorphism_tmMorph.length_expand]; omega) =
      w[j] := by
  induction w generalizing j with
  | nil => simp at hj
  | cons b w ih =>
    cases j with
    | zero => simp [WordMorphism.expand_cons, tmMorph_mapLetter]
    | succ j =>
      simp only [WordMorphism.expand_cons, tmMorph_mapLetter, List.cons_append,
        List.nil_append]
      have hlen : 2 * (j + 1) = (2 * j) + 1 + 1 := by omega
      simpa [hlen] using ih (Nat.lt_of_succ_lt_succ hj)

private lemma getElem_tmMorph_expand_odd (w : List Bool) {j : ℕ} (hj : j < w.length) :
    (tmMorph.expand w)[2 * j + 1]'(by rw [isUniformMorphism_tmMorph.length_expand]; omega) =
      !w[j] := by
  induction w generalizing j with
  | nil => simp at hj
  | cons b w ih =>
    cases j with
    | zero => simp [WordMorphism.expand_cons, tmMorph_mapLetter]
    | succ j =>
      simp only [WordMorphism.expand_cons, tmMorph_mapLetter, List.cons_append,
        List.nil_append]
      have hlen : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 := by omega
      simpa [hlen] using ih (Nat.lt_of_succ_lt_succ hj)

private lemma even_of_drop_take_tmMorph_pow_succ {n i : ℕ} {c : Bool} {w : List Bool}
    (hn : 1 ≤ n)
    (hi : i + 2 ^ (n + 1) ≤ ((tmMorph.pow (n + 1)).expand w).length)
    (heq : (((tmMorph.pow (n + 1)).expand w).drop i).take (2 ^ (n + 1)) =
      (tmMorph.pow (n + 1)).mapLetter c) :
    Even i := by
  by_contra hodd
  have himod : i % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hodd)
  set j := i / 2
  have hij : i = 2 * j + 1 := by omega
  set v := (tmMorph.pow n).expand w
  have hexp : (tmMorph.pow (n + 1)).expand w = tmMorph.expand v := by
    rw [WordMorphism.pow_succ, WordMorphism.expand_comp]
  have hlenv : (tmMorph.expand v).length = 2 * v.length :=
    isUniformMorphism_tmMorph.length_expand v
  have h4 : 4 ≤ 2 ^ (n + 1) := by
    have : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
    rw [pow_succ]; omega
  rw [hexp] at hi heq
  have hj1 : j + 1 < v.length := by omega
  have hget1 := congrArg (fun l ↦ l[1]?) heq
  have hget2 := congrArg (fun l ↦ l[2]?) heq
  have hlt1 : 1 < (((tmMorph.expand v).drop i).take (2 ^ (n + 1))).length := by
    simp only [List.length_take, List.length_drop]; omega
  have hlt2 : 2 < (((tmMorph.expand v).drop i).take (2 ^ (n + 1))).length := by
    simp only [List.length_take, List.length_drop]; omega
  have hr1 : 1 < ((tmMorph.pow (n + 1)).mapLetter c).length := by
    rw [length_tmMorph_pow_mapLetter]; omega
  have hr2 : 2 < ((tmMorph.pow (n + 1)).mapLetter c).length := by
    rw [length_tmMorph_pow_mapLetter]; omega
  rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hr1,
    List.getElem_take, List.getElem_drop,
    getElem_tmMorph_pow_mapLetter (n + 1) c hr1] at hget1
  rw [List.getElem?_eq_getElem hlt2, List.getElem?_eq_getElem hr2,
    List.getElem_take, List.getElem_drop,
    getElem_tmMorph_pow_mapLetter (n + 1) c hr2] at hget2
  have hi1 : i + 1 = 2 * (j + 1) := by omega
  have hi2 : i + 2 = 2 * (j + 1) + 1 := by omega
  have lhs1 : (tmMorph.expand v)[i + 1]'(by omega) = v[j + 1] := by
    simpa only [hi1] using getElem_tmMorph_expand_even v hj1
  have lhs2 : (tmMorph.expand v)[i + 2]'(by omega) = !v[j + 1] := by
    simpa only [hi2] using getElem_tmMorph_expand_odd v hj1
  have ht1 : TauCeti.thueMorse 1 = true := TauCeti.thueMorse_one
  have ht2 : TauCeti.thueMorse 2 = true := by
    simpa using TauCeti.thueMorse_two_pow 1
  rw [lhs1, ht1] at hget1
  rw [lhs2, ht2] at hget2
  cases hvc : v[j + 1] <;> cases c <;> simp_all

private lemma drop_take_tmMorph_pow_succ_of_even {n j : ℕ} {c : Bool} {w : List Bool}
    (heq : (((tmMorph.pow (n + 1)).expand w).drop (2 * j)).take (2 ^ (n + 1)) =
      (tmMorph.pow (n + 1)).mapLetter c) :
    (((tmMorph.pow n).expand w).drop j).take (2 ^ n) = (tmMorph.pow n).mapLetter c := by
  have hexp : (tmMorph.pow (n + 1)).expand w = tmMorph.expand ((tmMorph.pow n).expand w) := by
    rw [WordMorphism.pow_succ, WordMorphism.expand_comp]
  have hmap : (tmMorph.pow (n + 1)).mapLetter c =
      tmMorph.expand ((tmMorph.pow n).mapLetter c) := by
    rw [WordMorphism.pow_succ, WordMorphism.comp_mapLetter]
  rw [hexp, drop_tmMorph_expand, pow_succ', take_tmMorph_expand, hmap] at heq
  exact tmMorph_expand_injective heq

/-- Lemma `l:blocks` (a), iff form: in `μ^n(a ā)` (`1 ≤ n`), the `n`-block `μ^n(c)` occurs
at position `i` iff `(i = 0 ∧ c = a)` or `(i = 2 ^ n ∧ c = !a)`. -/
theorem block_occurrences_tm_pow_ne_iff {a c : Bool} {n i : ℕ} (hn : 1 ≤ n)
    (hi : i + 2 ^ n ≤ ((tmMorph.pow n).expand [a, !a]).length) :
    (((tmMorph.pow n).expand [a, !a]).drop i).take (2 ^ n) = (tmMorph.pow n).mapLetter c ↔
      (i = 0 ∧ c = a) ∨ (i = 2 ^ n ∧ c = !a) := by
  constructor
  · intro heq
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero =>
        simp only [Nat.zero_add, WordMorphism.pow_one, WordMorphism.expand_cons,
          WordMorphism.expand_nil, tmMorph_mapLetter, List.append_nil, List.cons_append,
          List.nil_append, List.length_cons, List.length_nil, pow_one] at hi heq ⊢
        have hi2 : i ≤ 2 := by omega
        interval_cases i <;> cases a <;> cases c <;> simp_all
      | succ m =>
        have hn1 : 1 ≤ m + 1 := by omega
        obtain ⟨j, hj⟩ := even_of_drop_take_tmMorph_pow_succ hn1 hi heq
        obtain rfl : i = 2 * j := by omega
        have hj_bound : j + 2 ^ (m + 1) ≤ ((tmMorph.pow (m + 1)).expand [a, !a]).length := by
          simp only [length_tmMorph_pow_expand, List.length_cons, List.length_nil] at hi ⊢
          rw [pow_succ'] at hi; omega
        have heq' := drop_take_tmMorph_pow_succ_of_even heq
        rcases ih hn1 hj_bound heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨by rw [← pow_succ'], rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [WordMorphism.expand_cons]
    · simp [WordMorphism.expand_cons]

/-- Lemma `l:blocks` (a): in `μ^n(a ā)` (`1 ≤ n`), `n`-blocks occur only at `0` and `2 ^ n`. -/
theorem block_occurrences_tm_pow_ne {a c : Bool} {n i : ℕ} (hn : 1 ≤ n)
    (hi : i + 2 ^ n ≤ ((tmMorph.pow n).expand [a, !a]).length)
    (heq : (((tmMorph.pow n).expand [a, !a]).drop i).take (2 ^ n) =
      (tmMorph.pow n).mapLetter c) :
    i = 0 ∨ i = 2 ^ n :=
  ((block_occurrences_tm_pow_ne_iff hn hi).mp heq).imp And.left And.left

/-- Lemma `l:blocks` (b), iff form: in `μ^n(a a)` (`1 ≤ n`), the `n`-block `μ^n(c)` occurs
at position `i` iff `(i = 0 ∧ c = a)`, `(i = 2 ^ (n - 1) ∧ c = !a)`, or `(i = 2 ^ n ∧ c = a)`. -/
theorem block_occurrences_tm_pow_eq_iff {a c : Bool} {n i : ℕ} (hn : 1 ≤ n)
    (hi : i + 2 ^ n ≤ ((tmMorph.pow n).expand [a, a]).length) :
    (((tmMorph.pow n).expand [a, a]).drop i).take (2 ^ n) = (tmMorph.pow n).mapLetter c ↔
      (i = 0 ∧ c = a) ∨ (i = 2 ^ (n - 1) ∧ c = !a) ∨ (i = 2 ^ n ∧ c = a) := by
  constructor
  · intro heq
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero =>
        simp only [Nat.zero_add, WordMorphism.pow_one, WordMorphism.expand_cons,
          WordMorphism.expand_nil, tmMorph_mapLetter, List.append_nil, List.cons_append,
          List.nil_append, List.length_cons, List.length_nil, pow_one, Nat.sub_self,
          pow_zero] at hi heq ⊢
        have hi2 : i ≤ 2 := by omega
        interval_cases i <;> cases a <;> cases c <;> simp_all
      | succ m =>
        have hn1 : 1 ≤ m + 1 := by omega
        obtain ⟨j, hj⟩ := even_of_drop_take_tmMorph_pow_succ hn1 hi heq
        obtain rfl : i = 2 * j := by omega
        have hj_bound : j + 2 ^ (m + 1) ≤ ((tmMorph.pow (m + 1)).expand [a, a]).length := by
          simp only [length_tmMorph_pow_expand, List.length_cons, List.length_nil] at hi ⊢
          rw [pow_succ'] at hi; omega
        have heq' := drop_take_tmMorph_pow_succ_of_even heq
        rcases ih hn1 hj_bound heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · refine Or.inr (Or.inl ⟨?_, rfl⟩)
          rw [Nat.add_sub_cancel, Nat.add_sub_cancel, ← pow_succ']
        · exact Or.inr (Or.inr ⟨by rw [← pow_succ'], rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [WordMorphism.expand_cons]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, WordMorphism.pow_add, WordMorphism.pow_one,
        WordMorphism.expand_comp, WordMorphism.comp_mapLetter, tmMorph_mapLetter, Bool.not_not]
      have hexp : tmMorph.expand [a, a] = [a, !a, a, !a] := by
        simp [WordMorphism.expand_cons, tmMorph_mapLetter]
      rw [hexp, WordMorphism.expand_cons, List.drop_left' (length_tmMorph_pow_mapLetter m a),
        WordMorphism.expand_cons, WordMorphism.expand_cons, WordMorphism.expand_cons,
        WordMorphism.expand_nil, List.append_nil, ← List.append_assoc,
        WordMorphism.expand_cons, WordMorphism.expand_singleton]
      exact List.take_left' (by simp [pow_succ', two_mul])
    · simp [WordMorphism.expand_cons]

/-- Lemma `l:blocks` (b): in `μ^n(a a)` (`1 ≤ n`), `n`-blocks occur only at `0`, `2 ^ (n - 1)`,
and `2 ^ n`. -/
theorem block_occurrences_tm_pow_eq {a c : Bool} {n i : ℕ} (hn : 1 ≤ n)
    (hi : i + 2 ^ n ≤ ((tmMorph.pow n).expand [a, a]).length)
    (heq : (((tmMorph.pow n).expand [a, a]).drop i).take (2 ^ n) =
      (tmMorph.pow n).mapLetter c) :
    i = 0 ∨ i = 2 ^ (n - 1) ∨ i = 2 ^ n :=
  ((block_occurrences_tm_pow_eq_iff hn hi).mp heq).elim
    (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr (h.imp And.left And.left))

end LemmaBlocks

/-! ### 3. Lemma `l:intersection`: Overlap of Two `k`-Prefixes -/

section LemmaIntersection

private lemma prefix_suffix_overlap_eq {k : ℕ} {u s s' : List Bool}
    (hs : s.length = k) (hs' : s'.length = k)
    (hpre : s <+: u) (hsuf : s' <:+ u) (hgt : k < u.length) (hle : u.length < 2 * k) :
    s.drop (u.length - k) = s'.take (2 * k - u.length) := by
  obtain ⟨r, hr⟩ := hpre
  obtain ⟨l, hl⟩ := hsuf
  have hllen : l.length = u.length - k := by
    have := congrArg List.length hl
    rw [List.length_append, hs'] at this; omega
  refine List.ext_getElem (by simp [hs, hs']; omega) fun i hi₁ hi₂ ↦ ?_
  have hi : i < 2 * k - u.length := by
    simp only [List.length_take, hs'] at hi₂
    omega
  rw [List.getElem_drop, List.getElem_take]
  have hu1 : u[u.length - k + i]'(by omega) = s[u.length - k + i]'(by omega) := by
    have := congrArg (·[u.length - k + i]?) hr
    have hlt1 : u.length - k + i < s.length := by omega
    have hlt2 : u.length - k + i < u.length := by omega
    simp only [List.getElem?_eq_getElem hlt2, List.getElem?_append_left hlt1,
      List.getElem?_eq_getElem hlt1, Option.some.injEq] at this
    exact this.symm
  have hu2 : u[u.length - k + i]'(by omega) = s'[i]'(by omega) := by
    have := congrArg (·[u.length - k + i]?) hl
    have hlt2 : u.length - k + i < u.length := by omega
    have hge : l.length ≤ u.length - k + i := by omega
    have hsub : u.length - k + i - l.length = i := by omega
    simp only [List.getElem?_eq_getElem hlt2, List.getElem?_append_right hge, hsub,
      List.getElem?_eq_getElem (by omega : i < s'.length), Option.some.injEq] at this
    exact this.symm
  exact hu1.symm.trans hu2

private lemma take_drop_of_prefix {α : Type*} {s w : List α} (hpre : s <+: w) {j m : ℕ}
    (hjm : j + m ≤ s.length) :
    (s.drop j).take m = (w.drop j).take m := by
  obtain ⟨t, rfl⟩ := hpre
  refine List.ext_getElem (by simp; omega) fun r hr₁ _ ↦ ?_
  have hr : r < m := (by simpa [List.length_take] using hr₁ : r < m ∧ _).1
  simp [List.getElem_take, List.getElem_drop,
    List.getElem_append_left (by omega : j + r < s.length)]

private lemma kPrefix_intersection_gt_of_not_pos_pow {k : ℕ} (hk : 1 ≤ k)
    (hnot : ¬ ∃ n : ℕ, 1 ≤ n ∧ k = 2 ^ n) {u s s' : List Bool}
    (hs : IsKPrefix k s) (hs' : IsKPrefix k s') (hpre : s <+: u) (hsuf : s' <:+ u)
    (hgt : k < u.length) : 3 * k < 2 * u.length := by
  by_contra hle
  push Not at hle
  have hk1 : k ≠ 1 := by rintro rfl; omega
  have hk2 : k ≠ 2 := by rintro rfl; exact hnot ⟨1, le_rfl, rfl⟩
  have hk3 : 3 ≤ k := by omega
  set n := Nat.log 2 k
  have hn1 : 1 ≤ n := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlo : 2 ^ n ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hhi : k < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by decide) k
  have hne : k ≠ 2 ^ n := fun h ↦ hnot ⟨n, hn1, h⟩
  have hlt : 2 ^ n < k := Nat.lt_of_le_of_ne hlo (Ne.symm hne)
  set j := u.length - k
  have hj1 : 1 ≤ j := by omega
  have hj_le : 2 * j ≤ k := by omega
  have hj_lt : j < 2 ^ n := by rw [pow_succ'] at hhi; omega
  have hdrop : s.drop j = s'.take (k - j) := by
    rw [show k - j = 2 * k - u.length by omega]
    exact prefix_suffix_overlap_eq hs.length_eq hs'.length_eq hpre hsuf hgt (by omega)
  rcases eq_or_lt_of_le hn1 with hn_eq | hn2
  · have hn1' : n = 1 := hn_eq.symm
    rw [hn1'] at hlt hhi
    have hk_eq : k = 3 := by omega
    have hj_eq : j = 1 := by omega
    subst hk_eq
    rw [hj_eq] at hdrop
    have he0 := congrArg (·[0]?) hdrop
    have he1 := congrArg (·[1]?) hdrop
    have hs1 : 1 < s.length := by rw [hs.length_eq]; omega
    have hs2 : 2 < s.length := by rw [hs.length_eq]; omega
    have hs'0 : 0 < s'.length := by rw [hs'.length_eq]; omega
    have hs'1 : 1 < s'.length := by rw [hs'.length_eq]; omega
    simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_take_of_lt (by omega : 0 < 2),
      List.getElem?_take_of_lt (by omega : 1 < 2), List.getElem?_eq_getElem hs1,
      List.getElem?_eq_getElem hs2, List.getElem?_eq_getElem hs'0,
      List.getElem?_eq_getElem hs'1, Option.some.injEq] at he0 he1
    have hseq : s[1] = s[2] := (hs.getElem_eq_iff (by omega) (by omega)).mpr (by
      rw [TauCeti.thueMorse_one, show (2 : ℕ) = 2 ^ 1 by rfl, TauCeti.thueMorse_two_pow])
    have hs'eq : s'[0] = s'[1] := he0.symm.trans (hseq.trans he1)
    have htm : TauCeti.thueMorse 0 = TauCeti.thueMorse 1 :=
      (hs'.getElem_eq_iff (by omega) (by omega)).mp hs'eq
    rw [TauCeti.thueMorse_zero, TauCeti.thueMorse_one] at htm
    exact Bool.noConfusion htm
  · have hm1 : 1 ≤ n - 1 := by omega
    have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hkj : 2 ^ (n - 1) < k - j := by omega
    have hj_pow : j + 2 ^ (n - 1) < k := by omega
    have hsub_take : (s.drop j).take (2 ^ (n - 1)) = s'.take (2 ^ (n - 1)) := by
      have h1 := congrArg (List.take (2 ^ (n - 1))) hdrop
      rw [List.take_take, Nat.min_eq_left hkj.le] at h1
      exact h1
    have hs'_block : IsNBlock (n - 1) (s'.take (2 ^ (n - 1))) :=
      (isKPrefix_two_pow_iff_isNBlock (n - 1) _).mp (hs'.take (by omega))
    rcases isNBlock_iff.mp hs'_block with ⟨b, hb⟩
    rw [hb] at hsub_take
    obtain ⟨a, ha⟩ := isKPrefix_prefix_tmMorph_pow hs hhi.le
    have hsplit : (tmMorph.pow (n + 1)).mapLetter a =
        (tmMorph.pow (n - 1)).expand [a, !a, !a, a] := by
      have hadd : n + 1 = (n - 1) + 2 := by omega
      rw [hadd, WordMorphism.pow_add, WordMorphism.comp_mapLetter]
      have h2 : (tmMorph.pow 2).mapLetter a = [a, !a, !a, a] := by cases a <;> decide
      rw [h2]
    have hslice := (take_drop_of_prefix ha (by rw [hs.length_eq]; exact hj_pow.le)).symm.trans
      hsub_take
    rw [hsplit] at hslice
    have hcand : j = 2 ^ (n - 1) ∨ (2 ≤ n ∧ j = 3 * 2 ^ (n - 2)) := by
      by_cases hjle : j ≤ 2 ^ (n - 1)
      · have hpre2 : (tmMorph.pow (n - 1)).expand [a, !a] <+:
            (tmMorph.pow (n - 1)).expand [a, !a, !a, a] :=
          (tmMorph.pow (n - 1)).expand_prefix_of_prefix ⟨[!a, a], rfl⟩
        have hjbound : j + 2 ^ (n - 1) ≤ ((tmMorph.pow (n - 1)).expand [a, !a]).length := by
          simp only [length_tmMorph_pow_expand, List.length_cons, List.length_nil]
          omega
        rw [← take_drop_of_prefix hpre2 hjbound] at hslice
        rcases block_occurrences_tm_pow_ne hm1 hjbound hslice with h0 | hmid
        · exact absurd hj1 (by omega)
        · exact Or.inl hmid
      · have hjgt : 2 ^ (n - 1) < j := by omega
        set j' := j - 2 ^ (n - 1)
        have hj'_pos : 1 ≤ j' := by omega
        have hj'_lt : j' < 2 ^ (n - 1) := by omega
        have hexp4 : (tmMorph.pow (n - 1)).expand [a, !a, !a, a] =
            (tmMorph.pow (n - 1)).mapLetter a ++
              ((tmMorph.pow (n - 1)).expand [!a, !a] ++ (tmMorph.pow (n - 1)).mapLetter a) := by
          simp [WordMorphism.expand_cons, List.append_assoc]
        have hdropj : ((tmMorph.pow (n - 1)).expand [a, !a, !a, a]).drop j =
            (((tmMorph.pow (n - 1)).expand [!a, !a]).drop j') ++
              (tmMorph.pow (n - 1)).mapLetter a := by
          rw [hexp4, show j = ((tmMorph.pow (n - 1)).mapLetter a).length + j' by
            rw [length_tmMorph_pow_mapLetter]; omega, ← List.drop_drop, List.drop_left,
            List.drop_append_of_le_length (by simp; omega)]
        rw [hdropj, List.take_append_of_le_length (by simp; omega)] at hslice
        have hj'bound : j' + 2 ^ (n - 1) ≤ ((tmMorph.pow (n - 1)).expand [!a, !a]).length := by
          simp; omega
        rcases block_occurrences_tm_pow_eq hm1 hj'bound hslice with h0 | hmid | hend
        · omega
        · rw [show (n - 1) - 1 = n - 2 by omega] at hmid
          refine Or.inr ⟨hn2, ?_⟩
          have hp2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
            conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
          omega
        · omega
    have hs'_diff : s'[0]'(by rw [hs'.length_eq]; omega) ≠
        s'[2 ^ (n - 1)]'(by rw [hs'.length_eq]; omega) := by
      intro heq
      have htm := (hs'.getElem_eq_iff (by omega) (by omega)).mp heq
      rw [TauCeti.thueMorse_zero, TauCeti.thueMorse_two_pow] at htm
      exact Bool.noConfusion htm
    have hs_eq_at : TauCeti.thueMorse j = TauCeti.thueMorse (j + 2 ^ (n - 1)) → False := by
      intro htm
      have hs0 := congrArg (·[0]?) hdrop
      have hs1 := congrArg (·[2 ^ (n - 1)]?) hdrop
      have hs0' : s[j]'(by rw [hs.length_eq]; omega) = s'[0]'(by rw [hs'.length_eq]; omega) := by
        simp only [List.getElem?_drop, Nat.add_zero,
          List.getElem?_take_of_lt (by omega : 0 < k - j),
          List.getElem?_eq_getElem (by rw [hs.length_eq]; omega : j < s.length),
          List.getElem?_eq_getElem (by rw [hs'.length_eq]; omega : 0 < s'.length),
          Option.some.injEq] at hs0
        exact hs0
      have hs1' : s[j + 2 ^ (n - 1)]'(by rw [hs.length_eq]; exact hj_pow) =
          s'[2 ^ (n - 1)]'(by rw [hs'.length_eq]; omega) := by
        simp only [List.getElem?_drop, List.getElem?_take_of_lt hkj,
          List.getElem?_eq_getElem (by rw [hs.length_eq]; exact hj_pow),
          List.getElem?_eq_getElem (by rw [hs'.length_eq]; omega : 2 ^ (n - 1) < s'.length),
          Option.some.injEq] at hs1
        exact hs1
      have hspq : s[j]'(by rw [hs.length_eq]; omega) =
          s[j + 2 ^ (n - 1)]'(by rw [hs.length_eq]; exact hj_pow) :=
        (hs.getElem_eq_iff (by omega) hj_pow).mpr htm
      exact hs'_diff (hs0'.symm.trans (hspq.trans hs1'))
    rcases hcand with hj_eq | ⟨_, hj_eq⟩
    · apply hs_eq_at
      rw [hj_eq, show 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n by omega,
        TauCeti.thueMorse_two_pow, TauCeti.thueMorse_two_pow]
    · have hp2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
      have h3 : TauCeti.thueMorse (3 * 2 ^ (n - 2)) = false := by
        have ht3 : TauCeti.thueMorse 3 = false := by
          rw [show (3 : ℕ) = 2 ^ 1 + 1 by decide,
            TauCeti.thueMorse_two_pow_add (m := 1) (r := 1) (by decide), TauCeti.thueMorse_one]
          rfl
        simpa [ht3] using ThueMorse.thueMorse_mul_two_pow_add (m := n - 2) (q := 3) (r := 0)
          (Nat.two_pow_pos _)
      have h5 : TauCeti.thueMorse (5 * 2 ^ (n - 2)) = false := by
        have ht5 : TauCeti.thueMorse 5 = false := by
          rw [show (5 : ℕ) = 2 ^ 2 + 1 by decide,
            TauCeti.thueMorse_two_pow_add (m := 2) (r := 1) (by decide), TauCeti.thueMorse_one]
          rfl
        simpa [ht5] using ThueMorse.thueMorse_mul_two_pow_add (m := n - 2) (q := 5) (r := 0)
          (Nat.two_pow_pos _)
      apply hs_eq_at
      rw [hj_eq, show 3 * 2 ^ (n - 2) + 2 ^ (n - 1) = 5 * 2 ^ (n - 2) by omega, h3, h5]

/-- Lemma `l:intersection` (inequality): for `k ≥ 1`, any word `u` with `|u| > k` beginning and
ending with a `k`-prefix satisfies `3 * k ≤ 2 * u.length`. -/
theorem kPrefix_intersection_ge {k : ℕ} (hk : 1 ≤ k) {u s s' : List Bool}
    (hs : IsKPrefix k s) (hs' : IsKPrefix k s') (hpre : s <+: u) (hsuf : s' <:+ u)
    (hgt : k < u.length) : 3 * k ≤ 2 * u.length := by
  by_cases hpow : ∃ n : ℕ, 1 ≤ n ∧ k = 2 ^ n
  · rcases hpow with ⟨n, hn, rfl⟩
    rcases eq_or_lt_of_le hn with rfl | hn2
    · omega
    · by_contra hlt
      push Not at hlt
      set j := u.length - 2 ^ n
      have hj1 : 1 ≤ j := by omega
      have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      have hj_lt : j < 2 ^ (n - 1) := by omega
      have hkj : 2 ^ (n - 1) ≤ 2 * 2 ^ n - u.length := by omega
      have hdrop := prefix_suffix_overlap_eq hs.length_eq hs'.length_eq hpre hsuf hgt (by omega)
      have hsub : (s.drop j).take (2 ^ (n - 1)) = s'.take (2 ^ (n - 1)) := by
        have h1 := congrArg (List.take (2 ^ (n - 1))) hdrop
        rw [List.take_take, Nat.min_eq_left hkj] at h1
        exact h1
      rcases isNBlock_iff.mp ((isKPrefix_two_pow_iff_isNBlock n s).mp hs) with ⟨a, rfl⟩
      rcases isNBlock_iff.mp ((isKPrefix_two_pow_iff_isNBlock (n - 1) _).mp
        (hs'.take (by omega))) with ⟨b, hb⟩
      rw [hb] at hsub
      have ha : (tmMorph.pow n).mapLetter a = (tmMorph.pow (n - 1)).expand [a, !a] := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [tmMorph_pow_succ_mapLetter, WordMorphism.expand_cons, WordMorphism.expand_singleton]
      rw [ha] at hsub
      have hbound : j + 2 ^ (n - 1) ≤ ((tmMorph.pow (n - 1)).expand [a, !a]).length := by
        simp only [length_tmMorph_pow_expand, List.length_cons, List.length_nil]
        omega
      rcases block_occurrences_tm_pow_ne (by omega : 1 ≤ n - 1) hbound hsub with
        h0 | hmid <;> omega
  · exact (kPrefix_intersection_gt_of_not_pos_pow hk hpow hs hs' hpre hsuf hgt).le

/-- Lemma `l:intersection` (equality characterization): for `k ≥ 1`, equality `2 * |u| = 3 * k`
is attained (by a word `u` of length `> k` starting and ending with a `k`-prefix) iff `k = 2 ^ n`
for some `n ≥ 1`. -/
theorem kPrefix_intersection_eq_iff {k : ℕ} (hk : 1 ≤ k) :
    (∃ (u s s' : List Bool), IsKPrefix k s ∧ IsKPrefix k s' ∧ s <+: u ∧ s' <:+ u ∧
      k < u.length ∧ 2 * u.length = 3 * k) ↔ ∃ n : ℕ, 1 ≤ n ∧ k = 2 ^ n := by
  constructor
  · rintro ⟨u, s, s', hs, hs', hpre, hsuf, hgt, heq⟩
    by_contra hnot
    have hlt := kPrefix_intersection_gt_of_not_pos_pow hk hnot hs hs' hpre hsuf hgt
    omega
  · rintro ⟨n, hn, rfl⟩
    let u := (tmMorph.pow (n - 1)).expand [false, true, false]
    let s := (tmMorph.pow n).mapLetter false
    let s' := (tmMorph.pow n).mapLetter true
    have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hs_eq : s = (tmMorph.pow (n - 1)).expand [false, true] := by
      dsimp [s]
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [tmMorph_pow_succ_mapLetter]
      simp
    have hs'_eq : s' = (tmMorph.pow (n - 1)).expand [true, false] := by
      dsimp [s']
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [tmMorph_pow_succ_mapLetter]
      simp
    have hu_len : u.length = 3 * 2 ^ (n - 1) := by
      change ((tmMorph.pow (n - 1)).expand [false, true, false]).length = 3 * 2 ^ (n - 1)
      rw [length_tmMorph_pow_expand]
      simp [mul_comm]
    refine ⟨u, s, s', (isKPrefix_two_pow_iff_isNBlock n s).mpr ⟨false, rfl⟩,
      (isKPrefix_two_pow_iff_isNBlock n s').mpr ⟨true, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [hs_eq]
      exact (tmMorph.pow (n - 1)).expand_prefix_of_prefix ⟨[false], rfl⟩
    · rw [hs'_eq]
      exact (tmMorph.pow (n - 1)).expand_suffix_of_suffix ⟨[false], rfl⟩
    · rw [hu_len, hpow_n]
      have := Nat.two_pow_pos (n - 1)
      omega
    · rw [hu_len, hpow_n]
      ring

end LemmaIntersection

/-! ### 4. Lemma `l:nointernal`: No Internal `k`-Prefix in a Concatenation of Two `k`-Prefixes -/

section LemmaNoInternal

/-- Lemma `l:nointernal`: if `k` is not a power of `2`, the concatenation `s₁ ++ s₂` of two
`k`-prefixes cannot contain a `k`-prefix `s` as an internal factor. -/
theorem not_internal_kPrefix_concat {k : ℕ} (hk : ¬ ∃ n : ℕ, k = 2 ^ n)
    {s₁ s₂ s x y : List Bool} (hs₁ : IsKPrefix k s₁) (hs₂ : IsKPrefix k s₂)
    (hs : IsKPrefix k s) (heq : s₁ ++ s₂ = x ++ s ++ y) :
    x = [] ∨ y = [] := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hxne, hyne⟩
  have hxpos : 0 < x.length := List.length_pos_of_ne_nil hxne
  have hypos : 0 < y.length := List.length_pos_of_ne_nil hyne
  have hsum : x.length + y.length = k := by
    have := congrArg List.length heq
    simp only [List.length_append, hs₁.length_eq, hs₂.length_eq, hs.length_eq] at this
    omega
  have hk1 : 1 ≤ k := by omega
  have hnot : ¬ ∃ n : ℕ, 1 ≤ n ∧ k = 2 ^ n := fun ⟨n, _, hn⟩ ↦ hk ⟨n, hn⟩
  have hpre1 : s₁ <+: x ++ s := by
    have hx_pre : x ++ s <+: s₁ ++ s₂ := ⟨y, by rw [heq, List.append_assoc]⟩
    have hs1_pre : s₁ <+: s₁ ++ s₂ := ⟨s₂, rfl⟩
    exact (List.prefix_or_prefix_of_prefix hs1_pre hx_pre).elim id fun h ↦ by
      have hlen := h.length_le
      simp only [List.length_append, hs₁.length_eq, hs.length_eq] at hlen
      omega
  have hsuf2 : s₂ <:+ s ++ y := by
    have hy_suf : s ++ y <:+ s₁ ++ s₂ := ⟨x, by rw [heq, List.append_assoc]⟩
    have hs2_suf : s₂ <:+ s₁ ++ s₂ := ⟨s₁, rfl⟩
    exact (List.suffix_or_suffix_of_suffix hs2_suf hy_suf).elim id fun h ↦ by
      have hlen := h.length_le
      simp only [List.length_append, hs₂.length_eq, hs.length_eq] at hlen
      omega
  have hlt1 := kPrefix_intersection_gt_of_not_pos_pow hk1 hnot hs₁ hs hpre1
    (List.suffix_append _ _) (by simp [hs.length_eq]; omega)
  have hlt2 := kPrefix_intersection_gt_of_not_pos_pow hk1 hnot hs hs₂
    (List.prefix_append _ _) hsuf2 (by simp [hs.length_eq]; omega)
  simp only [List.length_append, hs.length_eq] at hlt1 hlt2
  omega

end LemmaNoInternal

/-! ### 5. Lemma `l:periods`: Periodic Factors of `t` and Proper Periods of `k`-Prefixes -/

section LemmaPeriods

/-- Lemma `l:periods` (a): if `p = m * 2 ^ n` with `Odd m` (in particular for `5 ≤ m`), then
any factor `u` of `TauCeti.thueMorse` with bounded period `p` has length at most
`(m + 3) * 2 ^ n`. -/
theorem tm_factor_period_length_le {p m n : ℕ} (hp_eq : p = m * 2 ^ n) (hm : Odd m)
    {u : List Bool} (hu : List.IsFactorOfInf u TauCeti.thueMorse)
    (hper : List.HasBoundedPeriod u p) :
    u.length ≤ (m + 3) * 2 ^ n := by
  by_contra hgt
  push Not at hgt
  rw [add_mul] at hgt
  obtain ⟨s, hs⟩ := List.isFactorOfInf_iff.mp hu
  have hstep : ∀ j ≤ 3 * 2 ^ n,
      TauCeti.thueMorse (s + j) = TauCeti.thueMorse (s + j + m * 2 ^ n) := by
    intro j hj
    have hjp : j + p < u.length := by rw [hp_eq]; omega
    have hget := hper.getElem_eq_add hjp
    have hgetq : u[j]? = u[j + p]? := by
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hjp, hget]
    rw [← hs] at hgetq
    simp only [List.getElem?_infSlice, show j < u.length by omega, hjp, ↓reduceIte,
      Option.some.injEq] at hgetq
    simpa only [Nat.add_assoc, hp_eq] using hgetq
  set q := s / 2 ^ n
  set r₀ := s % 2 ^ n
  have hr₀ : r₀ < 2 ^ n := Nat.mod_lt s (Nat.two_pow_pos n)
  have hs_eq : s = q * 2 ^ n + r₀ := by
    rw [Nat.mul_comm q (2 ^ n)]
    exact (Nat.div_add_mod s (2 ^ n)).symm
  have hq_step : ∀ k ≤ 3, TauCeti.thueMorse (q + k) = TauCeti.thueMorse (q + k + m) := by
    intro k hk
    cases k with
    | zero =>
      have hy := hstep 0 (Nat.zero_le _)
      rw [Nat.add_zero, show s + m * 2 ^ n = s + 2 ^ n * m by ring] at hy
      exact ((ThueMorse.thueMorse_div_two_pow_add_iff n s m).mp hy.symm).symm
    | succ k' =>
      set j := (k' + 1) * 2 ^ n - r₀
      have hj : j ≤ 3 * 2 ^ n := by
        have : (k' + 1) * 2 ^ n ≤ 3 * 2 ^ n := Nat.mul_le_mul_right _ hk
        omega
      have hy_val : s + j = (q + (k' + 1)) * 2 ^ n := by
        have hrle : r₀ ≤ (k' + 1) * 2 ^ n := by
          have : 2 ^ n ≤ (k' + 1) * 2 ^ n := Nat.le_mul_of_pos_left _ (by omega)
          omega
        rw [hs_eq]
        calc q * 2 ^ n + r₀ + ((k' + 1) * 2 ^ n - r₀)
            = q * 2 ^ n + (r₀ + ((k' + 1) * 2 ^ n - r₀)) := by omega
          _ = q * 2 ^ n + (k' + 1) * 2 ^ n := by rw [Nat.add_sub_cancel' hrle]
          _ = (q + (k' + 1)) * 2 ^ n := by ring
      have hy := hstep j hj
      rw [hy_val, show (q + (k' + 1)) * 2 ^ n + m * 2 ^ n =
          (q + (k' + 1) + m) * 2 ^ n by ring, mul_comm (q + (k' + 1)) (2 ^ n),
        mul_comm (q + (k' + 1) + m) (2 ^ n), TauCeti.thueMorse_two_pow_mul,
        TauCeti.thueMorse_two_pow_mul] at hy
      exact hy
  have hne : ∀ k ≤ 2,
      TauCeti.thueMorse (q + k) ≠ TauCeti.thueMorse (q + k + 1) ∧
        TauCeti.thueMorse (q + k + m) ≠ TauCeti.thueMorse (q + k + m + 1) := by
    intro k hk
    have h0 := hq_step k (by omega)
    have h1 := hq_step (k + 1) (by omega)
    rcases Nat.even_or_odd (q + k) with hev | hodd
    · have hlt : TauCeti.thueMorse (q + k) ≠ TauCeti.thueMorse (q + k + 1) :=
        ThueMorse.thueMorse_ne_succ_of_even hev
      refine ⟨hlt, fun heq ↦ hlt ?_⟩
      rw [h0, show q + k + 1 = q + (k + 1) by omega, h1,
        show q + (k + 1) + m = q + k + m + 1 by omega]
      exact heq
    · have hev' : Even (q + k + m) := hodd.add_odd hm
      have hrt : TauCeti.thueMorse (q + k + m) ≠ TauCeti.thueMorse (q + k + m + 1) :=
        ThueMorse.thueMorse_ne_succ_of_even hev'
      refine ⟨fun heq ↦ hrt ?_, hrt⟩
      rw [← h0, show q + k + m + 1 = q + (k + 1) + m by omega, ← h1,
        show q + (k + 1) = q + k + 1 by omega]
      exact heq
  rcases Nat.even_or_odd q with hqev | hqodd
  · obtain ⟨c, hc⟩ := hqev.add_odd hm
    have hc1 : q + m = 2 * c + 1 := by omega
    have h0 := (hne 0 (by omega)).2
    have h1 := (hne 1 (by omega)).2
    have h2 := (hne 2 (by omega)).2
    rw [Nat.add_zero] at h0
    rw [show q + 1 + m = q + m + 1 by omega] at h1
    rw [show q + 2 + m = q + m + 2 by omega] at h2
    rw [hc1] at h0 h1 h2
    exact ThueMorse.not_thueMorse_odd_alt_four c ⟨h0, h1, h2⟩
  · obtain ⟨c, hc⟩ := hqodd
    have hq1 : q = 2 * c + 1 := by omega
    have h0 := (hne 0 (by omega)).1
    have h1 := (hne 1 (by omega)).1
    have h2 := (hne 2 (by omega)).1
    rw [Nat.add_zero] at h0
    rw [hq1] at h0 h1 h2
    exact ThueMorse.not_thueMorse_odd_alt_four c ⟨h0, h1, h2⟩

/-- Lemma `l:periods` (b)(i)–(iii): if a `k`-prefix has a proper period `p = m * 2 ^ n` with
`Odd m`, then `m ≠ 1`, `m = 3 → k ≤ 5 * 2 ^ n`, and `m = 5 → k ≤ 6 * 2 ^ n`. -/
theorem kPrefix_proper_period_bound {p m n k : ℕ} {s : List Bool}
    (hp_eq : p = m * 2 ^ n) (hm : Odd m) (hpk : p < k) (hs : IsKPrefix k s)
    (hper : List.HasBoundedPeriod s p) :
    m ≠ 1 ∧ (m = 3 → k ≤ 5 * 2 ^ n) ∧ (m = 5 → k ≤ 6 * 2 ^ n) := by
  have htm_eq : ∀ {i : ℕ}, i + p < k → TauCeti.thueMorse i = TauCeti.thueMorse (i + p) := by
    intro i hi
    have hget := hper.getElem_eq_add (hs.length_eq ▸ hi)
    exact (hs.getElem_eq_iff (by omega) hi).mp hget
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [one_mul] at hp_eq
    have heq := htm_eq (i := 0) (by rw [hp_eq]; omega)
    rw [Nat.zero_add, hp_eq, TauCeti.thueMorse_zero, TauCeti.thueMorse_two_pow] at heq
    exact Bool.noConfusion heq
  · rintro rfl
    by_contra hgt
    push Not at hgt
    have heq := htm_eq (i := 2 * 2 ^ n) (by rw [hp_eq]; omega)
    rw [hp_eq, show 2 * 2 ^ n + 3 * 2 ^ n = 5 * 2 ^ n by ring,
      mul_comm 2 (2 ^ n), mul_comm 5 (2 ^ n),
      TauCeti.thueMorse_two_pow_mul, TauCeti.thueMorse_two_pow_mul] at heq
    have h2 : TauCeti.thueMorse 2 = true := by simpa using TauCeti.thueMorse_two_pow 1
    have h5 : TauCeti.thueMorse 5 = false := by
      simpa using TauCeti.thueMorse_two_pow_add (m := 2) (r := 1) (by decide)
    rw [h2, h5] at heq
    exact Bool.noConfusion heq
  · rintro rfl
    by_contra hgt
    push Not at hgt
    have heq := htm_eq (i := 2 ^ n) (by rw [hp_eq]; omega)
    rw [hp_eq, show 2 ^ n + 5 * 2 ^ n = 6 * 2 ^ n by ring,
      TauCeti.thueMorse_two_pow, mul_comm 6 (2 ^ n), TauCeti.thueMorse_two_pow_mul] at heq
    have h6 : TauCeti.thueMorse 6 = false := by
      rw [show (6 : ℕ) = 2 * 3 by decide, TauCeti.thueMorse_two_mul,
        show (3 : ℕ) = 2 ^ 1 + 1 by decide, TauCeti.thueMorse_two_pow_add (m := 1) (r := 1)
          (by decide), TauCeti.thueMorse_one]
      rfl
    rw [h6] at heq
    exact Bool.noConfusion heq

end LemmaPeriods

end Papers.arxiv_2310_15064
