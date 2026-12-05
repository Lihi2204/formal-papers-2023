module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Conte, Nicola Cotumaccio, Travis
   Gagie, Giovanni Manzini, Nicola Prezza, Marinella Sciortino, "Computing matching statistics
   on Wheeler DFAs", arXiv:2301.05338, https://arxiv.org/abs/2301.05338. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05338.MatchingRecurrence
public import Papers.arxiv_2301_05338.RMQ
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `O(|𝒜|)`-Word Wheeler DFA Matching-Statistics Index

Constructs the concrete `O(|𝒜|)`-word data structure `WheelerMSIndex 𝒜` for Theorem 6
(`main.tex:373-375`) of Conte et al. (`arXiv:2301.05338`):

- **Sorted edge table**: enumerates the `|E|` transitions `(u, v)` in lexicographic `(v, u)` order;
  by Wheeler Axioms 1–2, `(λ(v), u)` is strictly increasing across the table (`edgeKey_strictMono`)
  while `v` is monotone (`edgeDst_mono`).
- **Encoded Wheeler LCP array**: using the Fine–Wilf bound (`wheelerLCP_eq_top_or_lt_two_mul`),
  encodes `wheelerLCP` into `[0, 2n]` (`2n ↦ ⊤`), preserving order and arbitrary thresholds `L`
  (`lcpEnc_le_iff`, `lcpEnc_lt_min_iff`), paired with the Lemma 5 `2(2n - 1) + o(n)`-bit RMQ
  augmentation (`rmqAugBits`).
- **Space bound**: `exists_wordCount_linear` proves `(buildMSIndex A).wordCount ≤ C * |𝒜|` for a
  universal constant `C`.

## Main definitions

- `Papers.arxiv_2301_05338.WheelerDFA.edgeCount`,
  `Papers.arxiv_2301_05338.WheelerDFA.dfaSize`,
  `Papers.arxiv_2301_05338.WheelerDFA.lcpEnc`,
  `Papers.arxiv_2301_05338.WheelerMSIndex`,
  `Papers.arxiv_2301_05338.buildMSIndex`

## Main results

- `Papers.arxiv_2301_05338.WheelerDFA.edgeKey_strictMono`
- `Papers.arxiv_2301_05338.WheelerDFA.lcpEnc_le_iff`,
  `Papers.arxiv_2301_05338.WheelerDFA.lcpEnc_lt_min_iff`
- `Papers.arxiv_2301_05338.exists_wordCount_linear`
-/

namespace Papers.arxiv_2301_05338

open WheelerDFA

public section

universe u v

variable {α : Type u} {Q : Type v} [LinearOrder α] [LinearOrder Q] [Fintype Q]
variable (A : WheelerDFA α Q)

/-- Finite set of edges encoded as `v * n + u < n * n` so the natural order sorts by `(v, u)`. -/
noncomputable def WheelerDFA.edgeFinset : Finset (Fin (Fintype.card Q * Fintype.card Q)) := by
  classical
  exact Finset.univ.filter fun idx ↦
    ∃ c : α,
      A.lts.Tr (A.stateEquiv ⟨idx.val % Fintype.card Q, Nat.mod_lt _ A.card_pos⟩) c
        (A.stateEquiv ⟨idx.val / Fintype.card Q, Nat.div_lt_of_lt_mul idx.isLt⟩)

/-- Number of directed edges `|E|` of `A`. -/
noncomputable def WheelerDFA.edgeCount : ℕ :=
  A.edgeFinset.card

/-- Automaton size `|𝒜| = |Q| + |E|`. -/
noncomputable def WheelerDFA.dfaSize : ℕ :=
  Fintype.card Q + A.edgeCount

/-- `A.dfaSize = Fintype.card Q + A.edgeCount`. -/
theorem WheelerDFA.dfaSize_eq : A.dfaSize = Fintype.card Q + A.edgeCount := by
  simp [WheelerDFA.dfaSize]

/-- Order isomorphism enumerating `edgeFinset` in increasing `(v, u)` order. -/
noncomputable def WheelerDFA.edgeEquiv :
    Fin A.edgeCount ≃o A.edgeFinset :=
  A.edgeFinset.orderIsoOfFin rfl

/-- Destination state index `v < n` of the `p`-th sorted edge. -/
noncomputable def WheelerDFA.edgeDst (p : Fin A.edgeCount) : Fin (Fintype.card Q) :=
  ⟨(A.edgeEquiv p).val.val / Fintype.card Q, Nat.div_lt_of_lt_mul (A.edgeEquiv p).val.isLt⟩

/-- Source state index `u < n` of the `p`-th sorted edge. -/
noncomputable def WheelerDFA.edgeSrc (p : Fin A.edgeCount) : Fin (Fintype.card Q) :=
  ⟨(A.edgeEquiv p).val.val % Fintype.card Q, Nat.mod_lt _ A.card_pos⟩

/-- Every entry `p : Fin A.edgeCount` corresponds to an actual transition in `A`. -/
theorem WheelerDFA.edge_tr (p : Fin A.edgeCount) :
    ∃ c : α, A.lts.Tr (A.stateEquiv (A.edgeSrc p)) c (A.stateEquiv (A.edgeDst p)) := by
  classical
  exact (Finset.mem_filter.mp (A.edgeEquiv p).property).2

/-- Every transition `(u, c, v)` of `A` appears at a unique sorted edge index `p`. -/
theorem WheelerDFA.exists_edge_of_tr {u v : Fin (Fintype.card Q)} {c : α}
    (htr : A.lts.Tr (A.stateEquiv u) c (A.stateEquiv v)) :
    ∃ p : Fin A.edgeCount, A.edgeSrc p = u ∧ A.edgeDst p = v := by
  classical
  have hn : 0 < Fintype.card Q := A.card_pos
  have hcode_lt : v.val * Fintype.card Q + u.val < Fintype.card Q * Fintype.card Q := by
    have hv1 : v.val + 1 ≤ Fintype.card Q := v.isLt
    calc v.val * Fintype.card Q + u.val
        < v.val * Fintype.card Q + Fintype.card Q := Nat.add_lt_add_left u.isLt _
      _ = (v.val + 1) * Fintype.card Q := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ Fintype.card Q * Fintype.card Q := Nat.mul_le_mul_right _ hv1
  let code : Fin (Fintype.card Q * Fintype.card Q) := ⟨v.val * Fintype.card Q + u.val, hcode_lt⟩
  have hdiv : code.val / Fintype.card Q = v.val := by
    dsimp only [code]
    rw [Nat.mul_comm v.val _, Nat.mul_add_div hn, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
  have hmod : code.val % Fintype.card Q = u.val := by
    dsimp only [code]
    rw [Nat.mul_comm v.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
  have hmem : code ∈ A.edgeFinset := by
    rw [WheelerDFA.edgeFinset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, c, ?_⟩
    have hsrc : (⟨code.val % Fintype.card Q, Nat.mod_lt _ hn⟩ : Fin (Fintype.card Q)) = u :=
      Fin.ext hmod
    have hdst : (⟨code.val / Fintype.card Q, Nat.div_lt_of_lt_mul code.isLt⟩ :
        Fin (Fintype.card Q)) = v := Fin.ext hdiv
    rw [hsrc, hdst]
    exact htr
  refine ⟨A.edgeEquiv.symm ⟨code, hmem⟩, ?_, ?_⟩
  · apply Fin.ext
    simpa only [WheelerDFA.edgeSrc, OrderIso.apply_symm_apply] using hmod
  · apply Fin.ext
    simpa only [WheelerDFA.edgeDst, OrderIso.apply_symm_apply] using hdiv

/-- The destination array `edgeDst` is monotone in the sorted edge index. -/
theorem WheelerDFA.edgeDst_mono : Monotone A.edgeDst := by
  intro p q hpq
  have hle : (A.edgeEquiv p).val.val ≤ (A.edgeEquiv q).val.val := A.edgeEquiv.monotone hpq
  exact Fin.mk_le_mk.mpr (Nat.div_le_div_right hle)

/-- Lexicographic strict comparison on edge keys `(a, u)`. -/
abbrev edgeKeyLt (a₁ : WithBot α) (u₁ : ℕ) (a₂ : WithBot α) (u₂ : ℕ) : Prop :=
  a₁ < a₂ ∨ (a₁ = a₂ ∧ u₁ < u₂)

/-- Lexicographic non-strict comparison on edge keys `(a, u)`. -/
abbrev edgeKeyLe (a₁ : WithBot α) (u₁ : ℕ) (a₂ : WithBot α) (u₂ : ℕ) : Prop :=
  a₁ < a₂ ∨ (a₁ = a₂ ∧ u₁ ≤ u₂)

/-- By Wheeler Axioms 1–2, the key `(λ(edgeDst p), edgeSrc p)` is strictly increasing in the
sorted edge index `p`. -/
theorem WheelerDFA.edgeKey_strictMono {p q : Fin A.edgeCount} (hpq : p < q) :
    edgeKeyLt (A.label (A.stateEquiv (A.edgeDst p))) (A.edgeSrc p).val
      (A.label (A.stateEquiv (A.edgeDst q))) (A.edgeSrc q).val := by
  have hcode : (A.edgeEquiv p).val.val < (A.edgeEquiv q).val.val := A.edgeEquiv.strictMono hpq
  have hdst_le : A.edgeDst p ≤ A.edgeDst q := A.edgeDst_mono (le_of_lt hpq)
  rcases eq_or_lt_of_le hdst_le with hdeq | hdlt
  · right
    refine ⟨by rw [hdeq], ?_⟩
    have hdiv1 := Nat.div_add_mod (A.edgeEquiv p).val.val (Fintype.card Q)
    have hdiv2 := Nat.div_add_mod (A.edgeEquiv q).val.val (Fintype.card Q)
    have hdv : (A.edgeEquiv p).val.val / Fintype.card Q =
        (A.edgeEquiv q).val.val / Fintype.card Q := congrArg Fin.val hdeq
    have hmul : Fintype.card Q * ((A.edgeEquiv p).val.val / Fintype.card Q) =
        Fintype.card Q * ((A.edgeEquiv q).val.val / Fintype.card Q) :=
      congrArg (Fintype.card Q * ·) hdv
    change (A.edgeEquiv p).val.val % Fintype.card Q < (A.edgeEquiv q).val.val % Fintype.card Q
    omega
  · obtain ⟨c₁, htr₁⟩ := A.edge_tr p
    obtain ⟨c₂, htr₂⟩ := A.edge_tr q
    have hl₁ : A.label (A.stateEquiv (A.edgeDst p)) = (c₁ : WithBot α) :=
      A.input_consistent _ c₁ _ htr₁
    have hl₂ : A.label (A.stateEquiv (A.edgeDst q)) = (c₂ : WithBot α) :=
      A.input_consistent _ c₂ _ htr₂
    have hvlt : A.stateEquiv (A.edgeDst p) < A.stateEquiv (A.edgeDst q) :=
      A.stateEquiv.strictMono hdlt
    have hlab_le : A.label (A.stateEquiv (A.edgeDst p)) ≤ A.label (A.stateEquiv (A.edgeDst q)) :=
      A.isWheeler.axiom1 _ _ hvlt
    rcases eq_or_lt_of_le hlab_le with hleq | hllt
    · right
      refine ⟨hleq, ?_⟩
      have hc_eq : c₁ = c₂ := WithBot.coe_injective (hl₁.symm.trans (hleq.trans hl₂))
      subst hc_eq
      have hu_lt : A.stateEquiv (A.edgeSrc p) < A.stateEquiv (A.edgeSrc q) :=
        A.isWheeler.axiom2 _ _ _ _ c₁ htr₁ htr₂ hvlt
      exact A.stateEquiv.strictMono.lt_iff_lt.mp hu_lt
    · exact Or.inl hllt

/-- Monotonicity of `edgeKeyLt _ _ a u` downward in the edge index `p`. -/
theorem WheelerDFA.edgeKeyLt_anti {p q : Fin A.edgeCount} (hpq : p ≤ q)
    {a : WithBot α} {u : ℕ}
    (hq : edgeKeyLt (A.label (A.stateEquiv (A.edgeDst q))) (A.edgeSrc q).val a u) :
    edgeKeyLt (A.label (A.stateEquiv (A.edgeDst p))) (A.edgeSrc p).val a u := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact hq
  · have hp := A.edgeKey_strictMono hlt
    rcases hp with h1 | ⟨h1, h2⟩ <;> rcases hq with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h1 h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, lt_trans h2 h4⟩

/-- Monotonicity of `edgeKeyLe _ _ a u` downward in the edge index `p`. -/
theorem WheelerDFA.edgeKeyLe_anti {p q : Fin A.edgeCount} (hpq : p ≤ q)
    {a : WithBot α} {u : ℕ}
    (hq : edgeKeyLe (A.label (A.stateEquiv (A.edgeDst q))) (A.edgeSrc q).val a u) :
    edgeKeyLe (A.label (A.stateEquiv (A.edgeDst p))) (A.edgeSrc p).val a u := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact hq
  · have hp := A.edgeKey_strictMono hlt
    rcases hp with h1 | ⟨h1, h2⟩ <;> rcases hq with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h1 h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, le_of_lt (lt_of_lt_of_le h2 h4)⟩

/-- Encoded Wheeler LCP array (`0..2n-2`): maps `⊤ ↦ 2n` and `(k : ENat) ↦ k`. By the Fine–Wilf
bound (`wheelerLCP_eq_top_or_lt_two_mul`), every entry lies in `[0, 2n]`. -/
noncomputable def WheelerDFA.lcpEnc (t : Fin (2 * Fintype.card Q - 1)) : ℕ :=
  if A.wheelerLCP t = ⊤ then 2 * Fintype.card Q else (A.wheelerLCP t).toNat

/-- Decode an entry `x ≤ 2n` of `lcpEnc` back to `ENat` (`2n ↦ ⊤`). -/
def decodeLCP (n x : ℕ) : ENat :=
  if x = 2 * n then ⊤ else (x : ENat)

/-- Minimum of an encoded `wheelerLCP` value `v` (where `2n` means `⊤`) and `m : ℕ`. -/
def minEncLCP (n v m : ℕ) : ℕ :=
  if v = 2 * n then m else min v m

/-- Every entry of `lcpEnc` is at most `2n`. -/
theorem WheelerDFA.lcpEnc_le (t : Fin (2 * Fintype.card Q - 1)) :
    A.lcpEnc t ≤ 2 * Fintype.card Q := by
  unfold WheelerDFA.lcpEnc
  rcases wheelerLCP_eq_top_or_lt_two_mul A t with htop | hlt
  · simp [htop]
  · have hne : A.wheelerLCP t ≠ ⊤ := ne_top_of_lt hlt
    simp only [hne, ↓reduceIte]
    have hcast : ((A.wheelerLCP t).toNat : ENat) < (2 * Fintype.card Q : ℕ) := by
      rwa [ENat.natCast_toNat hne]
    exact le_of_lt (Nat.cast_lt.mp hcast)

/-- `decodeLCP n (A.lcpEnc t) = A.wheelerLCP t` for every `t`. -/
theorem WheelerDFA.decodeLCP_lcpEnc (t : Fin (2 * Fintype.card Q - 1)) :
    decodeLCP (Fintype.card Q) (A.lcpEnc t) = A.wheelerLCP t := by
  unfold decodeLCP WheelerDFA.lcpEnc
  rcases wheelerLCP_eq_top_or_lt_two_mul A t with htop | hlt
  · simp [htop]
  · have hne : A.wheelerLCP t ≠ ⊤ := ne_top_of_lt hlt
    have hlt_nat : (A.wheelerLCP t).toNat < 2 * Fintype.card Q := by
      have hcast : ((A.wheelerLCP t).toNat : ENat) < (2 * Fintype.card Q : ℕ) := by
        rwa [ENat.natCast_toNat hne]
      exact Nat.cast_lt.mp hcast
    simp only [hne, ↓reduceIte, ne_of_lt hlt_nat, ENat.natCast_toNat hne]

/-- Order preservation of `lcpEnc`: `lcpEnc i ≤ lcpEnc j ↔ wheelerLCP i ≤ wheelerLCP j`. -/
theorem WheelerDFA.lcpEnc_le_iff (i j : Fin (2 * Fintype.card Q - 1)) :
    A.lcpEnc i ≤ A.lcpEnc j ↔ A.wheelerLCP i ≤ A.wheelerLCP j := by
  rw [← A.decodeLCP_lcpEnc i, ← A.decodeLCP_lcpEnc j]
  have hi := A.lcpEnc_le i
  have hj := A.lcpEnc_le j
  unfold decodeLCP
  split_ifs with h1 h2 h2
  · simp [h1, h2]
  · simp only [top_le_iff, ENat.natCast_ne_top, iff_false]
    omega
  · simp only [le_top, iff_true]
    omega
  · exact Nat.cast_le.symm

/-- Threshold comparison on `lcpEnc`: `lcpEnc t < min L (2n) ↔ wheelerLCP t < L` (exact even for
arbitrarily large `L ≥ 2n`). -/
theorem WheelerDFA.lcpEnc_lt_min_iff (t : Fin (2 * Fintype.card Q - 1)) (L : ℕ) :
    A.lcpEnc t < min L (2 * Fintype.card Q) ↔ A.wheelerLCP t < (L : ENat) := by
  rw [← A.decodeLCP_lcpEnc t]
  have ht := A.lcpEnc_le t
  unfold decodeLCP
  split_ifs with htop
  · simp [htop]
  · have hlt2n : A.lcpEnc t < 2 * Fintype.card Q := lt_of_le_of_ne ht htop
    rw [lt_min_iff, Nat.cast_lt]
    exact and_iff_left hlt2n

/-- Exact `ENat` cast of `minEncLCP n (A.lcpEnc t) m`. -/
theorem WheelerDFA.minEncLCP_lcpEnc_cast (t : Fin (2 * Fintype.card Q - 1)) (m : ℕ) :
    (minEncLCP (Fintype.card Q) (A.lcpEnc t) m : ENat) = min (A.wheelerLCP t) (m : ENat) := by
  rw [← A.decodeLCP_lcpEnc t]
  unfold minEncLCP decodeLCP
  split_ifs with htop
  · exact (min_eq_right le_top).symm
  · rcases le_total (A.lcpEnc t) m with h | h
    · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
    · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]

/-- Machine word width `w = rmqWordWidth (2n - 1) = Θ(log n)` of the matching-statistics index. -/
abbrev msWordWidth (n : ℕ) : ℕ :=
  rmqWordWidth (2 * n - 1)

/-- Concrete `O(|𝒜|)`-word data structure for computing matching statistics on a finite Wheeler
DFA `A` (`main.tex:373-375`). Every field is a concrete finite array or bit-packed vector. -/
structure WheelerMSIndex (A : WheelerDFA α Q) where
  /-- Sorted edge destinations `edgeDst[0..e-1]` (`e` words). -/
  edgeDstArr : Fin A.edgeCount → Fin (Fintype.card Q)
  /-- Sorted edge sources `edgeSrc[0..e-1]` (`e` words). -/
  edgeSrcArr : Fin A.edgeCount → Fin (Fintype.card Q)
  /-- Incoming label of each state `λ(u_k)` (`n` words). -/
  stateLabelArr : Fin (Fintype.card Q) → WithBot α
  /-- Minimum predecessor state index `minPredIdx[k]` (`n` words). -/
  minPredArr : Fin (Fintype.card Q) → Fin (Fintype.card Q)
  /-- Maximum predecessor state index `maxPredIdx[k]` (`n` words). -/
  maxPredArr : Fin (Fintype.card Q) → Fin (Fintype.card Q)
  /-- Encoded `wheelerLCP[0..2n-2]` with entries in `[0, 2n]` (`2n - 1` words). -/
  lcpArr : Fin (2 * Fintype.card Q - 1) → ℕ
  /-- Lemma 5 succinct `2(2n - 1) + o(n)`-bit RMQ/PSV/NSV augmentation for `lcpArr`. -/
  rmqBits : List Bool

/-- Construct the concrete matching-statistics index for any finite Wheeler DFA `A`. -/
noncomputable def buildMSIndex : WheelerMSIndex A where
  edgeDstArr := A.edgeDst
  edgeSrcArr := A.edgeSrc
  stateLabelArr := fun k ↦ A.label (A.stateEquiv k)
  minPredArr := fun k ↦ A.stateEquiv.symm (A.minPred (A.stateEquiv k))
  maxPredArr := fun k ↦ A.stateEquiv.symm (A.maxPred (A.stateEquiv k))
  lcpArr := A.lcpEnc
  rmqBits := rmqAugBits A.lcpEnc

/-- `edgeDstArr` field of `buildMSIndex A`. -/
@[simp]
theorem buildMSIndex_edgeDstArr : (buildMSIndex A).edgeDstArr = A.edgeDst := by
  simp [buildMSIndex]

/-- `edgeSrcArr` field of `buildMSIndex A`. -/
@[simp]
theorem buildMSIndex_edgeSrcArr : (buildMSIndex A).edgeSrcArr = A.edgeSrc := by
  simp [buildMSIndex]

/-- `stateLabelArr` field of `buildMSIndex A`. -/
@[simp]
theorem buildMSIndex_stateLabelArr (k : Fin (Fintype.card Q)) :
    (buildMSIndex A).stateLabelArr k = A.label (A.stateEquiv k) := by
  simp [buildMSIndex]

/-- `minPredArr` field of `buildMSIndex A`. -/
@[simp]
theorem buildMSIndex_minPredArr (k : Fin (Fintype.card Q)) :
    (buildMSIndex A).minPredArr k = A.stateEquiv.symm (A.minPred (A.stateEquiv k)) := by
  simp [buildMSIndex]

/-- `maxPredArr` field of `buildMSIndex A`. -/
@[simp]
theorem buildMSIndex_maxPredArr (k : Fin (Fintype.card Q)) :
    (buildMSIndex A).maxPredArr k = A.stateEquiv.symm (A.maxPred (A.stateEquiv k)) := by
  simp [buildMSIndex]

/-- `lcpArr` field of `buildMSIndex A`. -/
@[simp]
theorem buildMSIndex_lcpArr : (buildMSIndex A).lcpArr = A.lcpEnc := by
  simp [buildMSIndex]

/-- `rmqBits` field of `buildMSIndex A`. -/
@[simp]
theorem buildMSIndex_rmqBits : (buildMSIndex A).rmqBits = rmqAugBits A.lcpEnc := by
  simp [buildMSIndex]

/-- Exact total word count of `idx : WheelerMSIndex A` in `msWordWidth n`-bit words. -/
noncomputable def WheelerMSIndex.wordCount {A : WheelerDFA α Q} (idx : WheelerMSIndex A) : ℕ :=
  let n := Fintype.card Q
  let w := msWordWidth n
  2 * A.edgeCount + 3 * n + (2 * n - 1) + (idx.rmqBits.length + w - 1) / w

/-- **Space bound for Theorem 6 (`main.tex:374`)**: `(buildMSIndex A).wordCount ≤ C * |𝒜|` for a
universal constant `C` independent of `α`, `Q`, and `A`. -/
theorem exists_wordCount_linear :
    ∃ C : ℕ, ∀ {α : Type u} {Q : Type v} [LinearOrder α] [LinearOrder Q] [Fintype Q]
      (A : WheelerDFA α Q), (buildMSIndex A).wordCount ≤ C * A.dfaSize := by
  obtain ⟨C₀, hC₀⟩ := exists_rmqExtraBits_linear
  refine ⟨9 + 2 * C₀, fun {_} {Q} _ _ _ A ↦ ?_⟩
  unfold WheelerMSIndex.wordCount WheelerDFA.dfaSize buildMSIndex
  dsimp only
  have hw1 : 1 ≤ msWordWidth (Fintype.card Q) := one_le_rmqWordWidth (2 * Fintype.card Q - 1)
  have hbits : (rmqAugBits A.lcpEnc).length ≤ (4 + 2 * C₀) * Fintype.card Q := by
    have h1 := length_rmqAugBits_le A.lcpEnc
    have h2 := hC₀ (2 * Fintype.card Q - 1)
    have h3 : 2 * (2 * Fintype.card Q - 1) + C₀ * (2 * Fintype.card Q - 1) ≤
        (4 + 2 * C₀) * Fintype.card Q := by
      have hle : 2 * Fintype.card Q - 1 ≤ 2 * Fintype.card Q := Nat.sub_le _ _
      calc 2 * (2 * Fintype.card Q - 1) + C₀ * (2 * Fintype.card Q - 1)
          ≤ 2 * (2 * Fintype.card Q) + C₀ * (2 * Fintype.card Q) :=
            Nat.add_le_add (Nat.mul_le_mul_left 2 hle) (Nat.mul_le_mul_left C₀ hle)
        _ = (4 + 2 * C₀) * Fintype.card Q := by ring
    omega
  have hdiv_le : ((rmqAugBits A.lcpEnc).length + msWordWidth (Fintype.card Q) - 1) /
      msWordWidth (Fintype.card Q) ≤ (rmqAugBits A.lcpEnc).length := by
    rcases Nat.eq_zero_or_pos (rmqAugBits A.lcpEnc).length with h0 | hpos
    · rw [h0, zero_add]
      exact Nat.le_of_eq (Nat.div_eq_of_lt (by omega))
    · apply Nat.lt_succ_iff.mp
      apply Nat.div_lt_of_lt_mul
      have h1 : (rmqAugBits A.lcpEnc).length ≤
          msWordWidth (Fintype.card Q) * (rmqAugBits A.lcpEnc).length :=
        Nat.le_mul_of_pos_left _ hw1
      have h2 : msWordWidth (Fintype.card Q) * (rmqAugBits A.lcpEnc).length.succ =
          msWordWidth (Fintype.card Q) * (rmqAugBits A.lcpEnc).length +
            msWordWidth (Fintype.card Q) := by
        rw [Nat.succ_eq_add_one]; ring
      rw [h2]
      omega
  have h2e : 2 * A.edgeCount ≤ (9 + 2 * C₀) * A.edgeCount :=
    Nat.mul_le_mul_right _ (by omega)
  have h5n : 3 * Fintype.card Q + (2 * Fintype.card Q - 1) + (4 + 2 * C₀) * Fintype.card Q ≤
      (9 + 2 * C₀) * Fintype.card Q := by
    have : (9 + 2 * C₀) * Fintype.card Q = 5 * Fintype.card Q + (4 + 2 * C₀) * Fintype.card Q := by
      ring
    omega
  have hexpand : (9 + 2 * C₀) * (Fintype.card Q + A.edgeCount) =
      (9 + 2 * C₀) * Fintype.card Q + (9 + 2 * C₀) * A.edgeCount := by ring
  omega

end

end Papers.arxiv_2301_05338
