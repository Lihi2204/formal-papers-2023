module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Becker, Davide Cenzato, Sung-Hwan
   Kim, Bojana Kodric, Riccardo Maso, Nicola Prezza, "Random Wheeler Automata",
   arXiv:2307.07267, https://arxiv.org/abs/2307.07267. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07267.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Bijection Between Wheeler DFAs and Matrix-Vector Signatures

This module formalizes Section 3 (Equations (1)–(2), Lemma at line 424, Algorithm 4 `build_D`)
and Section 4.1 (Lemmas `lemma: O I relation`, surjectivity of `r`, left-inverse `f`, and
Corollary `cor:r is bijective`) of *Random Wheeler Automata* (`arXiv:2307.07267`):

* `encode` (`r : \mathcal{D}_{n, m, \sigma} \to \mathcal{R}_{n, m, \sigma}`): associates every
  `WDFA` to its out-transition matrix `O` and in-degree bit-vector `I`, proving `r(D) \in
  \mathcal{R}_{n, m, \sigma}` (Lemma at `main.tex:424`).
* `encode_delta_eq_bitRank`: Lemma `lemma: O I relation` (`main.tex:554`) relating `δ(u, j)` to
  `bitRank I (matRank O u j)`.
* `decode` and `buildD` (Algorithm 4, `main.tex:493`): explicit column-major iterative builder
  and closed-form decoder, proved identical (`buildD_eq_decode`).
* `encode_surjective` (`main.tex:566`), `decode_encode` / `buildD_encode` (`main.tex:588`),
  `encode_bijective`, and `wdfaEquivSignature` (Corollary `cor:r is bijective`, `main.tex:597`).
* Exact parameter characterization `nonempty_wdfa_iff` (`main.tex:294`) and verification of the
  running example from Figures 1–2.
-/

public section

namespace Papers.arxiv_2307_07267

/-! ## Encoding `r : WDFA n m σ → Signature n m σ` -/

/-- Out-transition matrix `O` of a `WDFA` (Equation (1), `main.tex:318`):
`O u j = true` iff `δ(u, j)` is defined. -/
@[expose]
def encodeO {n m σ : ℕ} (D : WDFA n m σ) : Matrix (Fin n) (Fin σ) Bool :=
  fun u j ↦ (D.δ u j).isSome

/-- Out-transition matrix `O ∈ \mathcal{O}_{n, \sigma, m}` associated to
`D ∈ \mathcal{D}_{n, m, σ}`. -/
@[expose]
def encodeOutMatrix {n m σ : ℕ} (D : WDFA n m σ) : OutMatrix n σ m where
  val := encodeO D
  norm_eq := by
    calc
      matNorm (encodeO D) = edgeCount D.δ := matNorm_isSome_eq_edgeCount D.δ
      _ = m := D.edgeCount_eq
  colNorm_pos := fun j ↦ by
    rcases D.effective j with ⟨u, v, huv⟩
    exact (colNorm_pos_iff (encodeO D) j).mpr ⟨u, by simp [encodeO, huv]⟩

/-- Prefix sum of in-degrees over non-source states strictly preceding `v`:
`∑_{0 < w < v} |δ^{in}(w)|`. -/
@[expose]
def statePrefixSum {n m σ : ℕ} (D : WDFA n m σ) (v : Fin n) : ℕ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ 0 < w.val ∧ w < v), inDeg D.δ w

theorem statePrefixSum_add_inDeg_le {n m σ : ℕ} (D : WDFA n m σ) {v : Fin n} (hv : 0 < v.val) :
    statePrefixSum D v + inDeg D.δ v ≤ m := by
  calc
    statePrefixSum D v + inDeg D.δ v
        = inDeg D.δ v + statePrefixSum D v := add_comm _ _
    _ = ∑ w ∈ insert v (Finset.univ.filter (fun w : Fin n ↦ 0 < w.val ∧ w < v)), inDeg D.δ w := by
      have hmem : v ∉ Finset.univ.filter (fun w : Fin n ↦ 0 < w.val ∧ w < v) := by simp
      rw [Finset.sum_insert hmem, statePrefixSum]
    _ ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin n ↦ 0 < w.val), inDeg D.δ w := by
      refine Finset.sum_le_sum_of_subset fun w hw ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with rfl | ⟨hpos, _⟩
      · exact hv
      · exact hpos
    _ = m := D.sum_inDeg_pos_eq

theorem statePrefixSum_lt {n m σ : ℕ} (D : WDFA n m σ) {v : Fin n} (hv : 0 < v.val) :
    statePrefixSum D v < m := by
  have hle := statePrefixSum_add_inDeg_le D hv
  have hpos := D.inDeg_pos_of_pos hv
  omega

theorem statePrefixSum_add_inDeg_le_of_lt {n m σ : ℕ} (D : WDFA n m σ) {v₁ v₂ : Fin n}
    (hv₁ : 0 < v₁.val) (hlt : v₁ < v₂) :
    statePrefixSum D v₁ + inDeg D.δ v₁ ≤ statePrefixSum D v₂ := by
  unfold statePrefixSum
  rw [add_comm]
  have hmem : v₁ ∉ Finset.univ.filter (fun w : Fin n ↦ 0 < w.val ∧ w < v₁) := by simp
  rw [← Finset.sum_insert hmem]
  refine Finset.sum_le_sum_of_subset fun w hw ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  rcases hw with rfl | ⟨hpos, hlt'⟩
  · exact ⟨hv₁, hlt⟩
  · exact ⟨hpos, lt_trans hlt' hlt⟩

theorem statePrefixSum_lt_of_lt {n m σ : ℕ} (D : WDFA n m σ) {v₁ v₂ : Fin n}
    (hv₁ : 0 < v₁.val) (hlt : v₁ < v₂) :
    statePrefixSum D v₁ < statePrefixSum D v₂ := by
  have hle := statePrefixSum_add_inDeg_le_of_lt D hv₁ hlt
  have hpos := D.inDeg_pos_of_pos hv₁
  omega

/-- In-transition bit-vector `I` of a `WDFA` (Equation (2), `main.tex:329`):
`I_k = 1` iff `k` is the starting position `∑_{0 < w < v} |δ^{in}(w)|` of some non-source state
`v > 0`. -/
@[expose]
def encodeI {n m σ : ℕ} (D : WDFA n m σ) : Fin m → Bool :=
  fun k ↦ decide (∃ v : Fin n, 0 < v.val ∧ k.val = statePrefixSum D v)

/-- For any non-source state `v` and index `i` within `v`'s in-edge interval
`statePrefixSum D v < i ≤ statePrefixSum D v + inDeg D.δ v`, `bitRank (encodeI D) i = v.val`. -/
theorem bitRank_encodeI_eq {n m σ : ℕ} (D : WDFA n m σ) {v : Fin n} (hv : 0 < v.val) {i : ℕ}
    (hlo : statePrefixSum D v < i) (hhi : i ≤ statePrefixSum D v + inDeg D.δ v) :
    bitRank (encodeI D) i = v.val := by
  rw [bitRank_eq_card_of_iff (S := Finset.univ.filter fun k : Fin m ↦
    k.val < i ∧ encodeI D k = true) (fun _ ↦ by simp)]
  have hbij :
      (Finset.univ.filter fun k : Fin m ↦ k.val < i ∧ encodeI D k = true).card =
        (Finset.univ.filter fun w : Fin n ↦ 0 < w.val ∧ w ≤ v).card := by
    refine (Finset.card_bij
      (fun (w : Fin n) (hw : w ∈ Finset.univ.filter fun w : Fin n ↦ 0 < w.val ∧ w ≤ v) ↦
        (⟨statePrefixSum D w,
          statePrefixSum_lt D (Finset.mem_filter.mp hw).2.1⟩ : Fin m))
      ?_ ?_ ?_).symm
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le hw.2 with rfl | hlt
        · exact hlo
        · exact lt_trans (statePrefixSum_lt_of_lt D hw.1 hlt) hlo
      · simp only [encodeI, decide_eq_true_eq]
        exact ⟨w, hw.1, rfl⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      have hval : statePrefixSum D w₁ = statePrefixSum D w₂ := congrArg Fin.val heq
      rcases lt_trichotomy w₁ w₂ with hlt | rfl | hgt
      · exact False.elim (ne_of_lt (statePrefixSum_lt_of_lt D hw₁.1 hlt) hval)
      · rfl
      · exact False.elim (ne_of_gt (statePrefixSum_lt_of_lt D hw₂.1 hgt) hval)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, encodeI, decide_eq_true_eq] at hk
      rcases hk with ⟨hki, w, hwpos, hkw⟩
      have hwle : w ≤ v := by
        by_contra hnot
        have hvlt : v < w := lt_of_not_ge hnot
        have hle := statePrefixSum_add_inDeg_le_of_lt D hv hvlt
        omega
      refine ⟨w, by simp [hwpos, hwle], Fin.ext hkw.symm⟩
  rw [hbij]
  have hcard :
      (Finset.univ.filter fun w : Fin n ↦ 0 < w.val ∧ w ≤ v).card =
        (Finset.Icc 1 v.val).card := by
    refine Finset.card_bij (fun w _ ↦ w.val) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hw ⊢
      exact ⟨hw.1, Fin.le_def.mp hw.2⟩
    · intro _ _ _ _ h
      exact Fin.ext h
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      refine ⟨⟨r, lt_of_le_of_lt hr.2 v.isLt⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hr.1, Fin.le_def.mpr hr.2⟩
  rw [hcard, Nat.card_Icc]
  omega

/-- The encoded vector `encodeI D` belongs to `\mathcal{I}_{m, n}` (`‖I‖ = n - 1`). -/
@[expose]
def encodeInVec {n m σ : ℕ} (D : WDFA n m σ) : InVec m n where
  val := encodeI D
  norm_eq := by
    rw [bitNorm_eq_card_of_iff (S := Finset.univ.filter fun k : Fin m ↦ encodeI D k = true)
      (fun _ ↦ by simp)]
    have hbij :
        (Finset.univ.filter fun k : Fin m ↦ encodeI D k = true).card =
          (Finset.univ.filter fun w : Fin n ↦ 0 < w.val).card := by
      refine (Finset.card_bij
        (fun (w : Fin n) (hw : w ∈ Finset.univ.filter fun w : Fin n ↦ 0 < w.val) ↦
          (⟨statePrefixSum D w, statePrefixSum_lt D (Finset.mem_filter.mp hw).2⟩ : Fin m))
        ?_ ?_ ?_).symm
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, encodeI, decide_eq_true_eq] at hw ⊢
        exact ⟨w, hw, rfl⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
        have hval : statePrefixSum D w₁ = statePrefixSum D w₂ := congrArg Fin.val heq
        rcases lt_trichotomy w₁ w₂ with hlt | rfl | hgt
        · exact False.elim (ne_of_lt (statePrefixSum_lt_of_lt D hw₁ hlt) hval)
        · rfl
        · exact False.elim (ne_of_gt (statePrefixSum_lt_of_lt D hw₂ hgt) hval)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, encodeI, decide_eq_true_eq] at hk
        rcases hk with ⟨w, hwpos, hkw⟩
        exact ⟨w, by simp [hwpos], Fin.ext hkw.symm⟩
    rw [hbij, card_pos_fin n]

/-- **Lemma (`main.tex:424`)**: For any `D ∈ \mathcal{D}_{n, m, \sigma}`, its encoding
`r(D) = (O, I)` lies in `\mathcal{R}_{n, m, \sigma}`. -/
@[expose]
def encode {n m σ : ℕ} (D : WDFA n m σ) : Signature n m σ where
  outMat := encodeOutMatrix D
  inVec := encodeInVec D
  bit_colStart := fun j ↦ by
    dsimp only [encodeInVec, encodeI]
    rw [decide_eq_true_eq, OutMatrix.colStart_val]
    dsimp only [encodeOutMatrix]
    set dests : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ ∃ u : Fin n, D.δ u j = some v
    have hne : dests.Nonempty := by
      rcases D.effective j with ⟨u, v, huv⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, huv⟩⟩⟩
    set vj : Fin n := dests.min' hne
    have hvj_mem : vj ∈ dests := Finset.min'_mem dests hne
    simp only [dests, Finset.mem_filter, Finset.mem_univ, true_and] at hvj_mem
    rcases hvj_mem with ⟨uj, huj⟩
    have hvj_pos : 0 < vj.val := (D.inDeg_pos_iff vj).mp ⟨uj, j, huj⟩
    refine ⟨vj, hvj_pos, ?_⟩
    have hcol :
        colPrefixSum (encodeO D) j =
          (Finset.univ.filter fun p : Fin n × Fin σ ↦ (D.δ p.1 p.2).isSome ∧ p.2 < j).card := by
      rw [colPrefixSum_eq_card_lt]
      rfl
    have hst :
        statePrefixSum D vj =
          (Finset.univ.filter fun p : Fin n × Fin σ ↦
            ∃ w : Fin n, D.δ p.1 p.2 = some w ∧ 0 < w.val ∧ w < vj).card := by
      unfold statePrefixSum
      simpa only [and_assoc] using sum_inDeg_filter_eq_card D.δ (fun w : Fin n ↦ 0 < w.val ∧ w < vj)
    rw [hcol, hst]
    congr 1
    ext ⟨u, k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨w, hwk⟩, hkj⟩
      exact ⟨w, hwk, (D.inDeg_pos_iff w).mp ⟨u, k, hwk⟩, D.wheeler.1 u uj w vj k j hwk huj hkj⟩
    · rintro ⟨w, hwk, _, hwlt⟩
      refine ⟨⟨w, hwk⟩, ?_⟩
      rcases lt_trichotomy k j with hlt | rfl | hgt
      · exact hlt
      · have hle : vj ≤ w :=
          Finset.min'_le dests w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hwk⟩⟩)
        exact False.elim (not_lt_of_ge hle hwlt)
      · exact False.elim (lt_asymm hwlt (D.wheeler.1 uj u vj w j k huj hwk hgt))

/-! ## Lemma `lemma: O I relation` (`main.tex:554`) -/

/-- **Lemma (`lemma: O I relation`, `main.tex:554`)**: Let `D ∈ \mathcal{D}_{n, m, \sigma}` and
`(O, I) = r(D)`. If `O_{u, j} = 1` and `i = rank(O, (u, j))`, then `δ(u, j)` is the state
`rank(I, i)` in `Fin n` (corresponding to `rank(I, i) + 1` in 1-indexed `[n]`). -/
theorem encode_delta_eq_bitRank {n m σ : ℕ} (D : WDFA n m σ) {u : Fin n} {j : Fin σ}
    (hO : (encode D).outMat.val u j = true) :
    ∃ hlt : bitRank (encode D).inVec.val (matRank (encode D).outMat.val u j) < n,
      D.δ u j = some ⟨bitRank (encode D).inVec.val (matRank (encode D).outMat.val u j), hlt⟩ := by
  have hisSome : (D.δ u j).isSome = true := hO
  rcases Option.isSome_iff_exists.mp hisSome with ⟨v, hv⟩
  have hvpos : 0 < v.val := (D.inDeg_pos_iff v).mp ⟨u, j, hv⟩
  -- Compare the column-major prefix of edges with in-edges to states `< v` and `≤ v`.
  set Slex : Finset (Fin n × Fin σ) :=
    Finset.univ.filter fun p : Fin n × Fin σ ↦
      (D.δ p.1 p.2).isSome = true ∧ (p.2 < j ∨ (p.2 = j ∧ p.1 ≤ u))
  set Slt : Finset (Fin n × Fin σ) :=
    Finset.univ.filter fun p : Fin n × Fin σ ↦
      ∃ w : Fin n, D.δ p.1 p.2 = some w ∧ 0 < w.val ∧ w < v
  set Sle : Finset (Fin n × Fin σ) :=
    Finset.univ.filter fun p : Fin n × Fin σ ↦
      ∃ w : Fin n, D.δ p.1 p.2 = some w ∧ 0 < w.val ∧ w ≤ v
  have hcard_lex : matRank (encode D).outMat.val u j = Slex.card :=
    matRank_eq_card_lex (encodeO D) u j
  have hcard_lt : statePrefixSum D v = Slt.card := by
    unfold statePrefixSum
    simpa only [Slt, and_assoc] using
      sum_inDeg_filter_eq_card D.δ (fun w : Fin n ↦ 0 < w.val ∧ w < v)
  have hcard_le : statePrefixSum D v + inDeg D.δ v = Sle.card := by
    rw [hcard_lt]
    exact card_inEdges_lt_add_inDeg D.δ hvpos
  have hlt_ssub : Slt ⊂ Slex := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun ⟨u', j'⟩ hp ↦ ?_, fun heq ↦ ?_⟩
    · simp only [Slt, Slex, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨w, hwp, _, hwlt⟩
      refine ⟨by simp [hwp], ?_⟩
      rcases lt_trichotomy j' j with hlt | rfl | hgt
      · exact Or.inl hlt
      · refine Or.inr ⟨rfl, ?_⟩
        by_contra hnot
        have hule : u ≤ u' := le_of_not_ge hnot
        exact not_le_of_gt hwlt (D.wheeler.wheeler_pred_le hv hwp hule)
      · exact False.elim (lt_asymm hwlt (D.wheeler.1 u u' v w j j' hv hwp hgt))
    · have hmem : (u, j) ∈ Slex := by simp [Slex, hv]
      rw [← heq] at hmem
      simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨w, hw, _, hwlt⟩
      rw [hv] at hw
      exact ne_of_lt hwlt (Option.some.inj hw).symm
  have hlex_sub : Slex ⊆ Sle := by
    intro ⟨u', j'⟩ hp
    simp only [Slex, Sle, Finset.mem_filter, Finset.mem_univ, true_and,
      Option.isSome_iff_exists] at hp ⊢
    rcases hp with ⟨⟨w, hwp⟩, hord⟩
    refine ⟨w, hwp, (D.inDeg_pos_iff w).mp ⟨u', j', hwp⟩, ?_⟩
    rcases hord with hlt | ⟨rfl, hule⟩
    · exact le_of_lt (D.wheeler.1 u' u w v j' j hwp hv hlt)
    · exact D.wheeler.wheeler_pred_le hwp hv hule
  have hlo : statePrefixSum D v < matRank (encode D).outMat.val u j := by
    rw [hcard_lt, hcard_lex]
    exact Finset.card_lt_card hlt_ssub
  have hhi : matRank (encode D).outMat.val u j ≤ statePrefixSum D v + inDeg D.δ v := by
    rw [hcard_lex, hcard_le]
    exact Finset.card_le_card hlex_sub
  have hbr : bitRank (encode D).inVec.val (matRank (encode D).outMat.val u j) = v.val :=
    bitRank_encodeI_eq D hvpos hlo hhi
  refine ⟨by rw [hbr]; exact v.isLt, ?_⟩
  rw [hv]
  congr 1
  exact Fin.ext hbr.symm

/-! ## General Rank Inversion Lemmas for Bit-vectors -/

/-- Discrete intermediate value property for `bitRank`: for any bit-vector `x : Fin m → Bool` and
any `1 ≤ r ≤ bitNorm x`, there exists a `1`-bit `k : Fin m` with `bitRank x (k.val + 1) = r`. -/
theorem bitRank_surj_Icc {m : ℕ} (x : Fin m → Bool) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ bitNorm x) :
    ∃ k : Fin m, x k = true ∧ bitRank x (k.val + 1) = r := by
  classical
  have hex : ∃ t : ℕ, t ≤ m ∧ r ≤ bitRank x t :=
    ⟨m, le_refl m, by rwa [bitRank_eq_bitNorm x (le_refl m)]⟩
  let t := Nat.find hex
  have ht_spec : t ≤ m ∧ r ≤ bitRank x t := Nat.find_spec hex
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    have := ht_spec.2
    rw [ht0, bitRank_zero] at this
    omega
  have ht_lt : t - 1 < m := by omega
  have hprev : bitRank x (t - 1) < r := by
    have hmin := Nat.find_min hex (m := t - 1) (by omega)
    push Not at hmin
    exact hmin (by omega)
  have hstep := bitRank_succ x ht_lt
  have hsucc : t - 1 + 1 = t := by omega
  rw [hsucc] at hstep
  have hxt : x ⟨t - 1, ht_lt⟩ = true := by
    by_contra hf
    simp only [hf, ↓reduceIte, add_zero] at hstep
    omega
  refine ⟨⟨t - 1, ht_lt⟩, hxt, ?_⟩
  simp only [hsucc, hxt, ↓reduceIte] at hstep ⊢
  omega

/-- If `x k = true`, then the number of positions `t : Fin m` with
`bitRank x (t.val + 1) < bitRank x (k.val + 1)` equals `k.val`. -/
theorem card_bitRank_lt_eq_of_true {m : ℕ} (x : Fin m → Bool) {k : Fin m} (hk : x k = true) :
    (Finset.univ.filter fun t : Fin m ↦ bitRank x (t.val + 1) < bitRank x (k.val + 1)).card =
      k.val := by
  have hsucc := bitRank_succ x k.isLt
  simp only [hk, ↓reduceIte] at hsucc
  have hset :
      (Finset.univ.filter fun t : Fin m ↦ bitRank x (t.val + 1) < bitRank x (k.val + 1)) =
        Finset.univ.filter fun t : Fin m ↦ t.val < k.val := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      by_contra hge
      have hmono : bitRank x (k.val + 1) ≤ bitRank x (t.val + 1) :=
        bitRank_mono x (by omega)
      omega
    · intro hlt
      have hmono : bitRank x (t.val + 1) ≤ bitRank x k.val :=
        bitRank_mono x (by omega)
      omega
  rw [hset]
  have hbij :
      (Finset.univ.filter fun t : Fin m ↦ t.val < k.val).card = (Finset.range k.val).card := by
    refine Finset.card_bij (fun t _ ↦ t.val) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at ht ⊢
      exact ht
    · intro _ _ _ _ h
      exact Fin.ext h
    · intro r hr
      simp only [Finset.mem_range] at hr
      exact ⟨⟨r, lt_trans hr k.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-! ## Decoding `decode : Signature n m σ → WDFA n m σ` and Algorithm 4 (`build_D`) -/

/-- Bounds `1 ≤ bitRank I (matRank O u j) < n` for every `1`-entry `(u, j)` of a signature. -/
theorem Signature.bitRank_bounds {n m σ : ℕ} (s : Signature n m σ) {u : Fin n} {j : Fin σ}
    (hO : s.outMat.val u j = true) :
    1 ≤ bitRank s.inVec.val (matRank s.outMat.val u j) ∧
      bitRank s.inVec.val (matRank s.outMat.val u j) < n := by
  have hσ : 0 < σ := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ j)
  have hm : 0 < m := by
    have := s.outMat.colPrefixSum_lt ⟨0, hσ⟩
    omega
  have hI0 : s.inVec.val ⟨0, hm⟩ = true := by
    have h0 := s.bit_colStart ⟨0, hσ⟩
    have hcs : s.outMat.colStart ⟨0, hσ⟩ = ⟨0, hm⟩ :=
      Fin.ext (colPrefixSum_zero s.outMat.val hσ)
    rwa [hcs] at h0
  have hpos : 1 ≤ bitRank s.inVec.val (matRank s.outMat.val u j) :=
    bitRank_pos_of_zero_true s.inVec.val (matRank_pos s.outMat.val hO) hm hI0
  have hle : bitRank s.inVec.val (matRank s.outMat.val u j) ≤ n - 1 := by
    simpa [s.inVec.norm_eq] using bitRank_le_bitNorm s.inVec.val (matRank s.outMat.val u j)
  exact ⟨hpos, by omega⟩

/-- Closed-form transition function decoded from a signature `(O, I) ∈ \mathcal{R}_{n, m, \sigma}`
(`main.tex:571`). -/
@[expose]
def decodeDelta {n m σ : ℕ} (s : Signature n m σ) (u : Fin n) (j : Fin σ) : Option (Fin n) :=
  if hO : s.outMat.val u j = true then
    some ⟨bitRank s.inVec.val (matRank s.outMat.val u j), (s.bitRank_bounds hO).2⟩
  else
    none

/-- Decoder `f : \mathcal{R}_{n, m, \sigma} \to \mathcal{D}_{n, m, \sigma}` (`main.tex:571`). -/
@[expose]
def decode {n m σ : ℕ} (s : Signature n m σ) : WDFA n m σ where
  δ := decodeDelta s
  edgeCount_eq := by
    rw [edgeCount_eq_card_of_iff
      (S := Finset.univ.filter fun p : Fin n × Fin σ ↦ s.outMat.val p.1 p.2 = true) (fun p ↦ by
        simp only [decodeDelta, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hO <;> simp [hO])]
    rw [← matNorm_eq_card_of_iff (O := s.outMat.val) (fun _ ↦ by simp)]
    exact s.outMat.norm_eq
  inDeg_pos_iff := fun v ↦ by
    constructor
    · rintro ⟨u, j, huv⟩
      unfold decodeDelta at huv
      by_cases hO : s.outMat.val u j = true
      · simp only [hO, ↓reduceDIte, Option.some.injEq] at huv
        have hv : bitRank s.inVec.val (matRank s.outMat.val u j) = v.val := congrArg Fin.val huv
        have hpos := (s.bitRank_bounds hO).1
        omega
      · simp only [hO, ↓reduceDIte, reduceCtorEq] at huv
    · intro hvpos
      have hr2 : v.val ≤ bitNorm s.inVec.val := by
        rw [s.inVec.norm_eq]
        omega
      rcases bitRank_surj_Icc s.inVec.val hvpos hr2 with ⟨k, _, hbr⟩
      set k' : Fin (matNorm s.outMat.val) := ⟨k.val, by rw [s.outMat.norm_eq]; exact k.isLt⟩
      set p := (nonzeroEntriesEquiv s.outMat.val).symm k'
      have hrank : matRank s.outMat.val p.1.1 p.1.2 = k.val + 1 := by
        have h1 : (nonzeroEntriesEquiv s.outMat.val p).val = k'.val :=
          congrArg Fin.val ((nonzeroEntriesEquiv s.outMat.val).apply_symm_apply k')
        rw [nonzeroEntriesEquiv_val] at h1
        change matRank s.outMat.val p.1.1 p.1.2 - 1 = k.val at h1
        have hp := matRank_pos s.outMat.val p.2
        omega
      refine ⟨p.1.1, p.1.2, ?_⟩
      unfold decodeDelta
      simp only [p.2, ↓reduceDIte, Option.some.injEq]
      exact Fin.ext (by simp only [hrank, hbr])
  effective := fun j ↦ by
    rcases (colNorm_pos_iff s.outMat.val j).mp (s.outMat.colNorm_pos j) with ⟨u, hu⟩
    exact ⟨u, ⟨bitRank s.inVec.val (matRank s.outMat.val u j), (s.bitRank_bounds hu).2⟩,
      by simp [decodeDelta, hu]⟩
  wheeler := by
    refine ⟨?_, ?_⟩
    · intro u v u' v' a a' hu hv haa'
      unfold decodeDelta at hu hv
      by_cases hOu : s.outMat.val u a = true
      · simp only [hOu, ↓reduceDIte, Option.some.injEq] at hu
        by_cases hOv : s.outMat.val v a' = true
        · simp only [hOv, ↓reduceDIte, Option.some.injEq] at hv
          have hu' : u'.val = bitRank s.inVec.val (matRank s.outMat.val u a) :=
            (congrArg Fin.val hu).symm
          have hv' : v'.val = bitRank s.inVec.val (matRank s.outMat.val v a') :=
            (congrArg Fin.val hv).symm
          rw [Fin.lt_def, hu', hv']
          have hle : matRank s.outMat.val u a ≤ (s.outMat.colStart a').val :=
            le_trans (matRank_le_colPrefixSum_add s.outMat.val u a)
              (colPrefixSum_add_colNorm_le_of_lt s.outMat.val haa')
          have hlt : (s.outMat.colStart a').val < matRank s.outMat.val v a' :=
            colPrefixSum_lt_matRank s.outMat.val hOv
          exact bitRank_lt_of_true s.inVec.val hle hlt (s.bit_colStart a')
        · simp only [hOv, ↓reduceDIte, reduceCtorEq] at hv
      · simp only [hOu, ↓reduceDIte, reduceCtorEq] at hu
    · intro u v u' v' a hu hv hne huv
      unfold decodeDelta at hu hv
      by_cases hOu : s.outMat.val u a = true
      · simp only [hOu, ↓reduceDIte, Option.some.injEq] at hu
        by_cases hOv : s.outMat.val v a = true
        · simp only [hOv, ↓reduceDIte, Option.some.injEq] at hv
          have hu' : u'.val = bitRank s.inVec.val (matRank s.outMat.val u a) :=
            (congrArg Fin.val hu).symm
          have hv' : v'.val = bitRank s.inVec.val (matRank s.outMat.val v a) :=
            (congrArg Fin.val hv).symm
          have hle : u'.val ≤ v'.val := by
            rw [hu', hv']
            exact bitRank_mono s.inVec.val
              (le_of_lt (matRank_lt_of_row_lt s.outMat.val hOv huv))
          have hnev : u'.val ≠ v'.val := fun h ↦ hne (Fin.ext h)
          exact Fin.lt_def.mpr (lt_of_le_of_ne hle hnev)
        · simp only [hOv, ↓reduceDIte, reduceCtorEq] at hv
      · simp only [hOu, ↓reduceDIte, reduceCtorEq] at hu

/-- State of Algorithm 4 (`build_D`, `main.tex:493`): current `1`-bit counter `i`, current
0-indexed destination state `v` (corresponding to `v - 1` in 1-indexed pseudocode), and
accumulated partial transition function `δ`. -/
@[ext]
structure BuildDState (n σ : ℕ) where
  /-- Number of nonzero entries of `O` processed so far (`i - 1` in 1-indexed notation). -/
  idx : ℕ
  /-- Current 0-indexed destination state (`v - 1` in 1-indexed notation). -/
  dest : ℕ
  /-- Accumulated partial transition function. -/
  δ : Fin n → Fin σ → Option (Fin n)

/-- Single inner-loop step of Algorithm 4 (`build_D`, lines 5–10 of `main.tex:505-511`) at
entry `(u, j)`. -/
@[expose]
def buildDStep {n m σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool) (I : Fin m → Bool)
    (st : BuildDState n σ) (u : Fin n) (j : Fin σ) : BuildDState n σ :=
  if O u j = true then
    let v' := if h : st.idx < m then
      if I ⟨st.idx, h⟩ = true then st.dest + 1 else st.dest
    else st.dest
    let δ' := if hv : v' < n then
      fun u' j' ↦ if u' = u ∧ j' = j then some ⟨v', hv⟩ else st.δ u' j'
    else st.δ
    ⟨st.idx + 1, v', δ'⟩
  else
    st

/-- Column-major scan of Algorithm 4 (`build_D`, `main.tex:503-513`): outer loop over
`j = 0, ..., σ - 1`, inner loop over `u = 0, ..., n - 1`. -/
@[expose]
def buildDRun {n m σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool) (I : Fin m → Bool) :
    BuildDState n σ :=
  (List.finRange σ).foldl
    (fun st j ↦ (List.finRange n).foldl (fun st' u ↦ buildDStep O I st' u j) st)
    ⟨0, 0, fun _ _ ↦ none⟩

/-- The transition function constructed by Algorithm 4 (`build_D`, `main.tex:493-515`). -/
@[expose]
def buildDDelta {n m σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool) (I : Fin m → Bool) :
    Fin n → Fin σ → Option (Fin n) :=
  (buildDRun O I).δ

/-- Invariant for the inner row loop of `buildDRun` across a prefix of rows in column `j`. -/
private theorem buildD_inner_invariant {n m σ : ℕ} (s : Signature n m σ) (j : Fin σ) :
    ∀ (k : ℕ), k ≤ n → ∀ (st : BuildDState n σ),
      st.idx = colPrefixSum s.outMat.val j →
      st.dest = bitRank s.inVec.val (colPrefixSum s.outMat.val j) →
      (∀ u' j', st.δ u' j' = if j' < j then decodeDelta s u' j' else none) →
      let st' := ((List.finRange n).take k).foldl
        (fun st' u ↦ buildDStep s.outMat.val s.inVec.val st' u j) st
      st'.idx = colPrefixSum s.outMat.val j + bitRank (fun u' ↦ s.outMat.val u' j) k ∧
      st'.dest = bitRank s.inVec.val
        (colPrefixSum s.outMat.val j + bitRank (fun u' ↦ s.outMat.val u' j) k) ∧
      (∀ u' j', st'.δ u' j' =
        if j' < j ∨ (j' = j ∧ u'.val < k) then decodeDelta s u' j' else none) := by
  intro k
  induction k with
  | zero =>
    intro _ st hidx hdest hδ
    simp only [List.take_zero, List.foldl_nil, bitRank_zero, add_zero, Nat.not_lt_zero, and_false,
      or_false]
    exact ⟨hidx, hdest, hδ⟩
  | succ k ih =>
    intro hk st hidx hdest hδ
    have hlt : k < n := by omega
    have htake : (List.finRange n).take (k + 1) =
        (List.finRange n).take k ++ [⟨k, hlt⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp [hlt])]
      simp
    simp only [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases ih (by omega) st hidx hdest hδ with ⟨hidx1, hdest1, hδ1⟩
    set st1 := ((List.finRange n).take k).foldl
      (fun st' u ↦ buildDStep s.outMat.val s.inVec.val st' u j) st
    have hbr_step := bitRank_succ (fun u' ↦ s.outMat.val u' j) hlt
    unfold buildDStep
    by_cases hO : s.outMat.val ⟨k, hlt⟩ j = true
    · simp only [hO, ↓reduceIte]
      have hbr_pos : bitRank (fun u' ↦ s.outMat.val u' j) (k + 1) =
          bitRank (fun u' ↦ s.outMat.val u' j) k + 1 := by
        simpa [hO] using hbr_step
      have hmr_eq : matRank s.outMat.val ⟨k, hlt⟩ j = st1.idx + 1 := by
        rw [matRank_of_true_eq_succ s.outMat.val hlt j hO, hidx1]
      have hidx_lt_m : st1.idx < m := by
        have hle := matRank_le_matNorm s.outMat.val ⟨k, hlt⟩ j
        rw [s.outMat.norm_eq, hmr_eq] at hle
        omega
      have hv'_eq :
          (if s.inVec.val ⟨st1.idx, hidx_lt_m⟩ = true then st1.dest + 1 else st1.dest) =
            bitRank s.inVec.val (st1.idx + 1) := by
        have hstepI := bitRank_succ s.inVec.val hidx_lt_m
        rw [hdest1, ← hidx1]
        split_ifs with hI
        · simp only [hI, ↓reduceIte] at hstepI; omega
        · simp only [hI, Bool.false_eq_true, ↓reduceIte, add_zero] at hstepI; omega
      have hv'_lt : bitRank s.inVec.val (st1.idx + 1) < n := by
        rw [← hmr_eq]
        exact (s.bitRank_bounds hO).2
      simp only [hidx_lt_m, ↓reduceDIte, hv'_eq, hv'_lt]
      refine ⟨?_, ?_, ?_⟩
      · rw [hidx1, hbr_pos]; omega
      · have hsum_eq : st1.idx + 1 =
            colPrefixSum s.outMat.val j + bitRank (fun u' ↦ s.outMat.val u' j) (k + 1) := by
          rw [hidx1, hbr_pos]; omega
        rw [hsum_eq]
      · intro u' j'
        by_cases heq : u' = ⟨k, hlt⟩ ∧ j' = j
        · rcases heq with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte, lt_irrefl, false_or, Nat.lt_succ_self, decodeDelta,
            hO, ↓reduceDIte]
          congr 1
          exact Fin.ext (by simp only [hmr_eq])
        · simp only [heq, ↓reduceIte]
          rw [hδ1 u' j']
          have hcond : (j' < j ∨ (j' = j ∧ u'.val < k)) ↔
              (j' < j ∨ (j' = j ∧ u'.val < k + 1)) := by
            constructor
            · rintro (h | ⟨rfl, h⟩)
              · exact Or.inl h
              · exact Or.inr ⟨rfl, Nat.lt_succ_of_lt h⟩
            · rintro (h | ⟨rfl, h⟩)
              · exact Or.inl h
              · refine Or.inr ⟨rfl, ?_⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt' | heq'
                · exact hlt'
                · exact False.elim (heq ⟨Fin.ext heq', rfl⟩)
          simp only [hcond]
    · simp only [hO, Bool.false_eq_true, ↓reduceIte]
      have hbr_neg : bitRank (fun u' ↦ s.outMat.val u' j) (k + 1) =
          bitRank (fun u' ↦ s.outMat.val u' j) k := by
        simpa [hO] using hbr_step
      refine ⟨?_, ?_, ?_⟩
      · rw [hidx1, hbr_neg]
      · rw [hdest1, hbr_neg]
      · intro u' j'
        rw [hδ1 u' j']
        by_cases heq : u' = ⟨k, hlt⟩ ∧ j' = j
        · rcases heq with ⟨rfl, rfl⟩
          simp [decodeDelta, hO]
        · have hcond : (j' < j ∨ (j' = j ∧ u'.val < k)) ↔
              (j' < j ∨ (j' = j ∧ u'.val < k + 1)) := by
            constructor
            · rintro (h | ⟨rfl, h⟩)
              · exact Or.inl h
              · exact Or.inr ⟨rfl, Nat.lt_succ_of_lt h⟩
            · rintro (h | ⟨rfl, h⟩)
              · exact Or.inl h
              · refine Or.inr ⟨rfl, ?_⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt' | heq'
                · exact hlt'
                · exact False.elim (heq ⟨Fin.ext heq', rfl⟩)
          simp only [hcond]

/-- **Algorithm 4 equivalence**: the iterative loop `buildDDelta` of Algorithm 4 (`main.tex:493`)
computes the exact transition function `decodeDelta s` for every signature `s` in
`\mathcal{R}_{n, m, \sigma}`. -/
theorem buildDDelta_eq_decodeDelta {n m σ : ℕ} (s : Signature n m σ) :
    buildDDelta s.outMat.val s.inVec.val = decodeDelta s := by
  have houter :
      ∀ (c : ℕ) (hc : c ≤ σ),
        let st := ((List.finRange σ).take c).foldl
          (fun st j ↦ (List.finRange n).foldl
            (fun st' u ↦ buildDStep s.outMat.val s.inVec.val st' u j) st)
          ⟨0, 0, fun _ _ ↦ none⟩
        st.idx = ∑ k ∈ Finset.univ.filter (fun k : Fin σ ↦ k.val < c), colNorm s.outMat.val k ∧
        st.dest = bitRank s.inVec.val
          (∑ k ∈ Finset.univ.filter (fun k : Fin σ ↦ k.val < c), colNorm s.outMat.val k) ∧
        (∀ u' j', st.δ u' j' = if j'.val < c then decodeDelta s u' j' else none) := by
    intro c
    induction c with
    | zero =>
      intro _
      simp
    | succ c ih =>
      intro hc
      have hlt : c < σ := by omega
      have htake : (List.finRange σ).take (c + 1) =
          (List.finRange σ).take c ++ [⟨c, hlt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hlt])]
        simp
      simp only [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases ih (by omega) with ⟨hidx1, hdest1, hδ1⟩
      have hpref :
          (∑ k ∈ Finset.univ.filter (fun k : Fin σ ↦ k.val < c), colNorm s.outMat.val k) =
            colPrefixSum s.outMat.val ⟨c, hlt⟩ :=
        (colPrefixSum_eq_sum_val_lt s.outMat.val ⟨c, hlt⟩).symm
      rw [hpref] at hidx1 hdest1
      have hδ1' :
          ∀ u' j', (((List.finRange σ).take c).foldl
            (fun st j ↦ (List.finRange n).foldl
              (fun st' u ↦ buildDStep s.outMat.val s.inVec.val st' u j) st)
            ⟨0, 0, fun _ _ ↦ none⟩).δ u' j' =
            if j' < ⟨c, hlt⟩ then decodeDelta s u' j' else none := by
        intro u' j'
        simpa [Fin.lt_def] using hδ1 u' j'
      have hinner := buildD_inner_invariant s ⟨c, hlt⟩ n (le_refl n) _ hidx1 hdest1 hδ1'
      have htake_n : (List.finRange n).take n = List.finRange n := by simp
      rw [htake_n] at hinner
      have hsum_succ :
          colPrefixSum s.outMat.val ⟨c, hlt⟩ + bitRank (fun u' ↦ s.outMat.val u' ⟨c, hlt⟩) n =
            ∑ k ∈ Finset.univ.filter (fun k : Fin σ ↦ k.val < c + 1), colNorm s.outMat.val k := by
        rw [bitRank_eq_bitNorm _ (le_refl n)]
        change colPrefixSum s.outMat.val ⟨c, hlt⟩ + colNorm s.outMat.val ⟨c, hlt⟩ = _
        rw [← hpref, add_comm]
        have hmem : (⟨c, hlt⟩ : Fin σ) ∉
            Finset.univ.filter (fun k : Fin σ ↦ k.val < c) := by simp
        rw [← Finset.sum_insert hmem]
        congr 1
        ext k
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
        omega
      refine ⟨by rw [hinner.1, hsum_succ], by rw [hinner.2.1, hsum_succ], ?_⟩
      intro u' j'
      rw [hinner.2.2 u' j']
      have hcond : (j' < ⟨c, hlt⟩ ∨ (j' = ⟨c, hlt⟩ ∧ u'.val < n)) ↔ j'.val < c + 1 := by
        simp only [Fin.lt_def, Fin.ext_iff, u'.isLt, and_true]
        omega
      simp only [hcond]
  have hfinal := houter σ (le_refl σ)
  have htake_σ : (List.finRange σ).take σ = List.finRange σ := by simp
  rw [htake_σ] at hfinal
  funext u j
  simpa [buildDDelta, buildDRun, j.isLt] using hfinal.2.2 u j

/-- Algorithm 4 (`build_D`, `main.tex:493`) packaged as a function
`\mathcal{R}_{n, m, \sigma} \to \mathcal{D}_{n, m, \sigma}`. -/
@[expose]
def buildD {n m σ : ℕ} (s : Signature n m σ) : WDFA n m σ where
  δ := buildDDelta s.outMat.val s.inVec.val
  edgeCount_eq := by rw [buildDDelta_eq_decodeDelta]; exact (decode s).edgeCount_eq
  inDeg_pos_iff := by rw [buildDDelta_eq_decodeDelta]; exact (decode s).inDeg_pos_iff
  effective := by rw [buildDDelta_eq_decodeDelta]; exact (decode s).effective
  wheeler := by rw [buildDDelta_eq_decodeDelta]; exact (decode s).wheeler

/-- Algorithm 4 (`buildD`) agrees identically with the closed-form decoder `decode`. -/
theorem buildD_eq_decode {n m σ : ℕ} (s : Signature n m σ) : buildD s = decode s :=
  WDFA.ext (buildDDelta_eq_decodeDelta s)

/-- Transition formula for `decode s` on a nonzero matrix entry `s.outMat.val u j = true`. -/
theorem decode_delta_of_true {n m σ : ℕ} (s : Signature n m σ) {u : Fin n} {j : Fin σ}
    (hO : s.outMat.val u j = true) :
    (decode s).δ u j =
      some ⟨bitRank s.inVec.val (matRank s.outMat.val u j), (s.bitRank_bounds hO).2⟩ := by
  simp only [decode, decodeDelta, hO, ↓reduceDIte]

/-- Transition formula for `decode s` on a zero matrix entry `s.outMat.val u j = false`. -/
theorem decode_delta_of_false {n m σ : ℕ} (s : Signature n m σ) {u : Fin n} {j : Fin σ}
    (hO : s.outMat.val u j = false) :
    (decode s).δ u j = none := by
  simp only [decode, decodeDelta, hO, Bool.false_eq_true, ↓reduceDIte]

/-! ## Surjectivity, Left-Inverse, and Bijectivity (Section 4.1, `main.tex:565-599`) -/

/-- **Lemma (`main.tex:588`)**: `decode` is a left-inverse of `encode`, i.e.,
`f(r(D)) = D` for every `D ∈ \mathcal{D}_{n, m, \sigma}`. -/
theorem decode_encode {n m σ : ℕ} (D : WDFA n m σ) : decode (encode D) = D := by
  apply WDFA.ext
  funext u j
  simp only [decode, decodeDelta]
  by_cases hO : (encode D).outMat.val u j = true
  · simp only [hO, ↓reduceDIte]
    rcases encode_delta_eq_bitRank D hO with ⟨hlt, hδ⟩
    rw [hδ]
  · simp only [hO, Bool.false_eq_true, ↓reduceDIte]
    cases h : D.δ u j with
    | none => rfl
    | some v => exact False.elim (hO (by simp [encode, encodeOutMatrix, encodeO, h]))

/-- **Lemma (`main.tex:588`, Algorithm 4 form)**: `buildD` (Algorithm 4) is a left-inverse of
`encode`, i.e., `build_D(r(D)) = D` for every `D ∈ \mathcal{D}_{n, m, \sigma}`. -/
theorem buildD_encode {n m σ : ℕ} (D : WDFA n m σ) : buildD (encode D) = D := by
  rw [buildD_eq_decode, decode_encode]

/-- Right-inverse identity `r(f(O, I)) = (O, I)` (`main.tex:568-583`). -/
theorem encode_decode {n m σ : ℕ} (s : Signature n m σ) : encode (decode s) = s := by
  apply Signature.ext
  · apply OutMatrix.ext
    funext u j
    simp only [encode, encodeOutMatrix, encodeO, decode, decodeDelta]
    split_ifs with hO <;> simp [hO]
  · apply InVec.ext
    funext k
    simp only [encode, encodeInVec, encodeI]
    -- Compute `statePrefixSum (decode s) v` via `nonzeroEntriesEquiv`.
    have hpref :
        ∀ v : Fin n, 0 < v.val →
          statePrefixSum (decode s) v =
            (Finset.univ.filter fun t : Fin m ↦
              bitRank s.inVec.val (t.val + 1) < v.val).card := by
      intro v _
      unfold statePrefixSum
      rw [sum_inDeg_filter_eq_card]
      set E : Finset (Fin n × Fin σ) :=
        Finset.univ.filter fun p : Fin n × Fin σ ↦
          ∃ w : Fin n, (decode s).δ p.1 p.2 = some w ∧ 0 < w.val ∧ w < v
      refine Finset.card_bij
        (fun p hp ↦
          ⟨matRank s.outMat.val p.1 p.2 - 1, by
            have hmem : ∃ w : Fin n, (decode s).δ p.1 p.2 = some w ∧ 0 < w.val ∧ w < v := by
              simpa [E] using hp
            rcases hmem with ⟨w, hδ, _, _⟩
            have hO : s.outMat.val p.1 p.2 = true := by
              by_contra hf
              simp [decode, decodeDelta, hf] at hδ
            have hpos := matRank_pos s.outMat.val hO
            have hle := matRank_le_matNorm s.outMat.val p.1 p.2
            rw [s.outMat.norm_eq] at hle
            omega⟩)
        ?_ ?_ ?_
      · intro p hp
        have hmem : ∃ w : Fin n, (decode s).δ p.1 p.2 = some w ∧ 0 < w.val ∧ w < v := by
          simpa [E] using hp
        rcases hmem with ⟨w, hδ, _, hwlt⟩
        have hO : s.outMat.val p.1 p.2 = true := by
          by_contra hf
          simp [decode, decodeDelta, hf] at hδ
        simp only [decode, decodeDelta, hO, ↓reduceDIte, Option.some.injEq] at hδ
        have hbr : bitRank s.inVec.val (matRank s.outMat.val p.1 p.2) = w.val :=
          congrArg Fin.val hδ
        have hpos := matRank_pos s.outMat.val hO
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsub : matRank s.outMat.val p.1 p.2 - 1 + 1 = matRank s.outMat.val p.1 p.2 := by
          omega
        rw [hsub, hbr]
        exact Fin.lt_def.mp hwlt
      · intro p₁ hp₁ p₂ hp₂ heq
        have hO₁ : s.outMat.val p₁.1 p₁.2 = true := by
          have hmem : ∃ w : Fin n, (decode s).δ p₁.1 p₁.2 = some w ∧ 0 < w.val ∧ w < v := by
            simpa [E] using hp₁
          rcases hmem with ⟨w, hδ, _, _⟩
          by_contra hf; simp [decode, decodeDelta, hf] at hδ
        have hO₂ : s.outMat.val p₂.1 p₂.2 = true := by
          have hmem : ∃ w : Fin n, (decode s).δ p₂.1 p₂.2 = some w ∧ 0 < w.val ∧ w < v := by
            simpa [E] using hp₂
          rcases hmem with ⟨w, hδ, _, _⟩
          by_contra hf; simp [decode, decodeDelta, hf] at hδ
        have hval : matRank s.outMat.val p₁.1 p₁.2 - 1 = matRank s.outMat.val p₂.1 p₂.2 - 1 :=
          congrArg Fin.val heq
        have hfin :
            nonzeroEntriesEquiv s.outMat.val ⟨p₁, hO₁⟩ =
              nonzeroEntriesEquiv s.outMat.val ⟨p₂, hO₂⟩ :=
          Fin.ext hval
        exact congrArg Subtype.val ((nonzeroEntriesEquiv s.outMat.val).injective hfin)
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        set t' : Fin (matNorm s.outMat.val) := ⟨t.val, by rw [s.outMat.norm_eq]; exact t.isLt⟩
        set p := (nonzeroEntriesEquiv s.outMat.val).symm t'
        have hrank : matRank s.outMat.val p.1.1 p.1.2 = t.val + 1 := by
          have h1 : (nonzeroEntriesEquiv s.outMat.val p).val = t'.val :=
            congrArg Fin.val ((nonzeroEntriesEquiv s.outMat.val).apply_symm_apply t')
          rw [nonzeroEntriesEquiv_val] at h1
          change matRank s.outMat.val p.1.1 p.1.2 - 1 = t.val at h1
          have hp := matRank_pos s.outMat.val p.2
          omega
        have hbounds := s.bitRank_bounds p.2
        refine ⟨p.1, ?_, Fin.ext (by simp only; omega)⟩
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨bitRank s.inVec.val (matRank s.outMat.val p.1.1 p.1.2), hbounds.2⟩,
          by simp [decode, decodeDelta, p.2], hbounds.1,
          Fin.lt_def.mpr (by simp only [hrank]; exact ht)⟩
    -- Now equate the boolean values at index `k`.
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨v, hvpos, hkv⟩
      rw [hpref v hvpos] at hkv
      have hr2 : v.val ≤ bitNorm s.inVec.val := by rw [s.inVec.norm_eq]; omega
      rcases bitRank_surj_Icc s.inVec.val hvpos hr2 with ⟨k₀, hk₀_true, hk₀_rank⟩
      have hk₀_val := card_bitRank_lt_eq_of_true s.inVec.val hk₀_true
      rw [hk₀_rank] at hk₀_val
      have heq : k = k₀ := Fin.ext (by omega)
      rwa [heq]
    · intro hk_true
      set r := bitRank s.inVec.val (k.val + 1)
      have hr1 : 1 ≤ r := by
        have hstep := bitRank_succ s.inVec.val k.isLt
        simp only [hk_true, ↓reduceIte] at hstep
        omega
      have hr2 : r ≤ n - 1 := by
        simpa [s.inVec.norm_eq] using bitRank_le_bitNorm s.inVec.val (k.val + 1)
      have hr_lt : r < n := by omega
      refine ⟨⟨r, hr_lt⟩, hr1, ?_⟩
      rw [hpref ⟨r, hr_lt⟩ hr1]
      exact (card_bitRank_lt_eq_of_true s.inVec.val hk_true).symm

/-- **Lemma (`main.tex:566`)**: The encoding `r : \mathcal{D}_{n, m, \sigma} \to
\mathcal{R}_{n, m, \sigma}` is surjective. -/
theorem encode_surjective (n m σ : ℕ) : Function.Surjective (encode (n := n) (m := m) (σ := σ)) :=
  fun s ↦ ⟨decode s, encode_decode s⟩

/-- **Corollary (`cor:r is bijective`, `main.tex:597`)**: The encoding `r : \mathcal{D}_{n, m, σ}
\to \mathcal{R}_{n, m, \sigma}` is bijective. -/
theorem encode_bijective (n m σ : ℕ) : Function.Bijective (encode (n := n) (m := m) (σ := σ)) :=
  ⟨Function.LeftInverse.injective (decode_encode (n := n) (m := m) (σ := σ)),
    encode_surjective n m σ⟩

/-- Explicit equivalence `\mathcal{D}_{n, m, \sigma} ≃ \mathcal{R}_{n, m, \sigma}` induced by
`encode` and `decode` (Corollary `cor:r is bijective`). -/
@[expose]
noncomputable def wdfaEquivSignature (n m σ : ℕ) : WDFA n m σ ≃ Signature n m σ where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode

/-- Exact parameter characterization for non-emptiness of `\mathcal{D}_{n, m, \sigma}`
(`main.tex:294`): `\mathcal{D}_{n, m, \sigma}` is nonempty iff `σ ≤ n - 1` and
`n - 1 ≤ m ≤ n * σ`. -/
theorem nonempty_wdfa_iff (n m σ : ℕ) :
    Nonempty (WDFA n m σ) ↔ σ ≤ n - 1 ∧ n - 1 ≤ m ∧ m ≤ n * σ := by
  constructor
  · rintro ⟨D⟩
    exact ⟨D.sigma_le, D.le_edgeCount, D.edgeCount_le⟩
  · rintro ⟨hσ, hlo, hhi⟩
    have hσm : σ ≤ m := le_trans hσ hlo
    rcases nonempty_outMatrix hσm hhi with ⟨O⟩
    rcases nonempty_validInVec O hσ hlo with ⟨I⟩
    exact ⟨decode ⟨O, I.inVec, I.bit_colStart⟩⟩

/-! ## Running Example Verification (Figures 1–2) -/

/-- Verification that the running example WDFA from Figure 1 (`n = 5`, `m = 6`, `σ = 2`)
encodes to the exact bit-vector `I = 101101` of Figure 2. -/
theorem runningExample_encodeI :
    (encode runningExampleWDFA).inVec.val = ![true, false, true, true, false, true] := by
  decide

/-- Verification that `buildD` (Algorithm 4) reconstructs `runningExampleWDFA` from its signature.
-/
theorem runningExample_roundtrip :
    buildD (encode runningExampleWDFA) = runningExampleWDFA :=
  buildD_encode runningExampleWDFA

end Papers.arxiv_2307_07267
