module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoham Letzter, Natasha Morrison, "Directed
   cycles with zero weight in Zpk", arXiv:2306.09033, https://arxiv.org/abs/2306.09033, DOI:
   https://doi.org/10.1016/j.jctb.2024.05.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09033.Defs
public import Papers.arxiv_2306_09033.Reduced
public import Papers.arxiv_2306_09033.Gadgets
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Proof: Inductive Bound and Theorems on $f(\mathbb{Z}_p^k)$

Formalization of Section 4 (`sec:proof`) and Section 1 (`thm:main`, `thm:pis2`) of Letzter and
Morrison, *Directed cycles with zero weight in $\mathbb{Z}_p^k$* (`arXiv:2306.09033`), proving the
inductive step $f_p(k) \le 60 \log_2(2k) \cdot h_p(10k)$ (`lem:step`) via Claims `cl:m1`,
`cl:z-size`, and `cl:Z-edges`, and deducing the main upper bounds on $f(\mathbb{Z}_p^k)$ and
$f(\mathbb{Z}_2^k)$.

## Main declarations

- `exists_slow_drop_index`: Claim `cl:m1`, finding an index $m \in [3, t]$ with
  $k - d_m \le 10(k - d_{m-2})$.
- `badVerts`, `card_badVerts_le`, `edge_weight_mem_stab_of_notMem_badVerts`,
  `exists_badSet_card_and_edges`: the bad vertex set $Z$, Claim `cl:z-size`
  ($|Z| \le 6m \cdot h_p(k - d_m)$), and Claim `cl:Z-edges` (every edge outside $Z$ has weight
  in $B_{m-2}$).
- `fp_le_step`: Lemma `lem:step`, $f_p(k) \le 60 \log_2(2k) \cdot h_p(10k)$ for prime $p$ and
  $k \ge 1$.
- `fp_le_main`: Theorem `thm:main`, $f_p(k) \le 600 p \cdot k (\log_2(10k))^2$ for prime $p$ and
  $k \ge 1$.
- `fp_two_le_of_one_le`, `fp_two_le`: Theorem `thm:pis2`, $f_2(k) \le 600 k \log_2(2k)$.

## Source correspondence

- Section 1 (`sec:intro`), `zero-cycle4.tex:190-200`: Theorems `thm:main` and `thm:pis2`.
- Section 4 (`sec:proof`), `zero-cycle4.tex:457-616`: Lemma `lem:step`, Claims `cl:m1`,
  `cl:z-size`, `cl:Z-edges`, and proofs of `thm:main` and `thm:pis2`.
-/

namespace Papers.arxiv_2306_09033

open scoped Pointwise

public section

section SlowDropClaim

/-- Claim `cl:m1`: for $k \ge 2$, $t \ge 10 \log_2 k$, and any sequence $d : \mathrm{Fin}\, t \to
\mathbb{N}$ with $d_i < k$ for all $i$, there exists $m \in [3, t]$ such that
$k - d_m \le 10(k - d_{m-2})$ (in 0-based indexing, `d ⟨m - 1, _⟩` and `d ⟨m - 3, _⟩`). -/
theorem exists_slow_drop_index {k t : ℕ} (hk : 2 ≤ k) (ht : 10 * Real.logb 2 (k : ℝ) ≤ (t : ℝ))
    (d : Fin t → ℕ) (hd : ∀ i : Fin t, d i < k) :
    ∃ m : ℕ, ∃ hm3 : 3 ≤ m, ∃ hmt : m ≤ t,
      k - d ⟨m - 1, by omega⟩ ≤ 10 * (k - d ⟨m - 3, by omega⟩) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk_ge1 : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hk_real
  have ht_ge10 : 10 ≤ t := by
    have : (10 : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  by_contra h
  push Not at h
  set r := (t - 1) / 2
  set c := (t - 1) % 2
  have hstep : ∀ (n : ℕ) (hn : 2 * n + c < t), 10 ^ n ≤ k - d ⟨2 * n + c, hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hdk := hd ⟨c, by omega⟩
      simp only [pow_zero, mul_zero, zero_add]
      omega
    | succ n ih =>
      intro hn
      have hn' : 2 * n + c < t := by omega
      have hih := ih hn'
      have hm := h (2 * (n + 1) + c + 1) (by omega) (by omega)
      have heq1 : (⟨2 * (n + 1) + c + 1 - 1, by omega⟩ : Fin t) = ⟨2 * (n + 1) + c, hn⟩ :=
        Fin.ext (by dsimp only; omega)
      have heq3 : (⟨2 * (n + 1) + c + 1 - 3, by omega⟩ : Fin t) = ⟨2 * n + c, hn'⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq1, heq3] at hm
      rw [pow_succ']
      omega
  have hrc : 2 * r + c = t - 1 := by omega
  have hr_le : 10 ^ r ≤ k := by
    have h1 := hstep r (by omega)
    omega
  have hr_real : (10 : ℝ) ^ r ≤ (k : ℝ) := by exact_mod_cast hr_le
  have ht_le_r : (t : ℝ) / 2 ≤ ((r + 1 : ℕ) : ℝ) := by
    have : t ≤ 2 * (r + 1) := by omega
    have h' : (t : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h5log_le : 5 * Real.logb 2 (k : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by linarith
  have h5log_nonneg : (0 : ℝ) ≤ 5 * Real.logb 2 (k : ℝ) := by linarith
  have hk5_eq : (k : ℝ) ^ (5 : ℕ) = (2 : ℝ) ^ (5 * Real.logb 2 (k : ℝ)) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
    norm_cast
  have h2_le_10 :
      (2 : ℝ) ^ (5 * Real.logb 2 (k : ℝ)) ≤ (10 : ℝ) ^ (5 * Real.logb 2 (k : ℝ)) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) h5log_nonneg
  have h10_le_r1 :
      (10 : ℝ) ^ (5 * Real.logb 2 (k : ℝ)) ≤ (10 : ℝ) ^ ((r + 1 : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h5log_le
  have h10_r1 : (10 : ℝ) ^ ((r + 1 : ℕ) : ℝ) = 10 * (10 : ℝ) ^ r := by
    rw [Real.rpow_natCast, pow_succ']
  have hk5_le : (k : ℝ) ^ (5 : ℕ) ≤ 10 * (k : ℝ) := by linarith
  have hk4_ge : (16 : ℝ) ≤ (k : ℝ) ^ (4 : ℕ) :=
    calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ (k : ℝ) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hk_real 4
  have hk5_gt : 10 * (k : ℝ) < (k : ℝ) ^ (5 : ℕ) := by
    have : (k : ℝ) ^ (5 : ℕ) = (k : ℝ) * (k : ℝ) ^ (4 : ℕ) := by ring
    nlinarith
  linarith

end SlowDropClaim

section BadVertexSet

variable {V : Type*}

private lemma exists_le_of_le_map {α β : Type*} (f : α → β) {S : Multiset α} {Q : Multiset β}
    (hQ : Q ≤ S.map f) : ∃ R ≤ S, R.map f = Q := by
  induction Q using Multiset.induction generalizing S with
  | empty => exact ⟨0, Multiset.zero_le S, rfl⟩
  | cons b Q ih =>
    have hb : b ∈ S.map f := Multiset.mem_of_le hQ (Multiset.mem_cons_self b Q)
    obtain ⟨a, haS, rfl⟩ := Multiset.mem_map.mp hb
    obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem haS
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at hQ
    obtain ⟨R, hRS', rfl⟩ := ih hQ
    exact ⟨a ::ₘ R, Multiset.cons_le_cons a hRS', Multiset.map_cons f a R⟩

private lemma exists_subset_isReduced_map_subsumFinset_eq {α B : Type*}
    [AddCommMonoid B] [DecidableEq B] (f : α → B) (G : Finset α) :
    ∃ H ⊆ G, IsReduced (H.val.map f) ∧
      (H.val.map f).subsumFinset = (G.val.map f).subsumFinset := by
  obtain ⟨U', hU'le, hU'red, hU'eq⟩ := exists_reduced_subset_subsumFinset_eq (G.val.map f)
  obtain ⟨R, hRle, hRmap⟩ := exists_le_of_le_map f hU'le
  have hRnd : R.Nodup := Multiset.nodup_of_le hRle G.nodup
  refine ⟨⟨R, hRnd⟩, fun x hx ↦ Multiset.mem_of_le hRle hx, ?_, ?_⟩
  · simpa [hRmap] using hU'red
  · simpa [hRmap] using hU'eq

private lemma union_val_of_disjoint {α : Type*} [DecidableEq α] {A B : Finset α}
    (hAB : Disjoint A B) : (A ∪ B).val = A.val + B.val := by
  rw [Multiset.ext]
  intro a
  rw [Multiset.count_add]
  by_cases haA : a ∈ A
  · have haB : a ∉ B := Finset.disjoint_left.mp hAB haA
    have haU : a ∈ A ∪ B := Finset.mem_union_left B haA
    rw [Multiset.count_eq_one_of_mem (A ∪ B).nodup haU,
      Multiset.count_eq_one_of_mem A.nodup haA,
      Multiset.count_eq_zero.mpr haB]
  · by_cases haB : a ∈ B
    · have haU : a ∈ A ∪ B := Finset.mem_union_right A haB
      rw [Multiset.count_eq_one_of_mem (A ∪ B).nodup haU,
        Multiset.count_eq_zero.mpr haA,
        Multiset.count_eq_one_of_mem B.nodup haB, zero_add]
    · have haU : a ∉ A ∪ B := fun h ↦ (Finset.mem_union.mp h).elim haA haB
      rw [Multiset.count_eq_zero.mpr haU,
        Multiset.count_eq_zero.mpr haA,
        Multiset.count_eq_zero.mpr haB]

private lemma card_biUnion_verts_le {t : ℕ} [DecidableEq V] {G : Fin t → Finset (Gadget V)}
    (hG : GadgetSeqValid G) {j : Fin t} {H : Finset (Gadget V)} (hH : H ⊆ G j) :
    (H.biUnion Gadget.verts).card ≤ 3 * H.card := by
  calc (H.biUnion Gadget.verts).card
      ≤ ∑ g ∈ H, g.verts.card := Finset.card_biUnion_le
    _ = ∑ _g ∈ H, 3 := Finset.sum_congr rfl fun g hg ↦ hG.card_verts_eq_three (hH hg)
    _ = 3 * H.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma exists_lex_of_le_of_lt {t : ℕ} {f g : Fin t → ℕ} {i₀ : Fin t}
    (hle : ∀ j : Fin t, j < i₀ → f j ≤ g j) (hlt : f i₀ < g i₀) :
    ∃ i : Fin t, (∀ j : Fin t, j < i → f j = g j) ∧ f i < g i := by
  let S : Finset (Fin t) := Finset.univ.filter fun j ↦ j ≤ i₀ ∧ f j < g j
  have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlt⟩⟩
  let i := S.min' hSne
  have hiS : i ∈ S := Finset.min'_mem S hSne
  have hi_le : i ≤ i₀ := (Finset.mem_filter.mp hiS).2.1
  have hi_lt : f i < g i := (Finset.mem_filter.mp hiS).2.2
  refine ⟨i, fun j hj ↦ ?_, hi_lt⟩
  have hj_lt_i₀ : j < i₀ := lt_of_lt_of_le hj hi_le
  have hj_le : f j ≤ g j := hle j hj_lt_i₀
  have hj_not : ¬ f j < g j := by
    intro hlt'
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hj_lt_i₀, hlt'⟩
    exact not_lt_of_ge (Finset.min'_le S j hjS) hj
  omega

private lemma subsumFinset_cons_mono {A : Type*} [AddCommMonoid A] [DecidableEq A]
    {S T : Multiset A} (hsub : S.subsumFinset ⊆ T.subsumFinset) (a : A) :
    (a ::ₘ S).subsumFinset ⊆ (a ::ₘ T).subsumFinset := by
  rw [Multiset.subsumFinset_cons, Multiset.subsumFinset_cons]
  intro z hz
  rcases Finset.mem_union.mp hz with hzS | hzA
  · exact Finset.mem_union_left _ (hsub hzS)
  · obtain ⟨y, hyS, rfl⟩ := Finset.mem_vadd_finset.mp hzA
    exact Finset.mem_union_right _ (Finset.mem_vadd_finset.mpr ⟨y, hsub hyS, rfl⟩)

private lemma subsumFinset_subset_union_of_quotient_eq {p k t : ℕ} [Fact p.Prime]
    [DecidableEq (Gadget V)] {w : V → V → Fin k → ZMod p} {G : Fin t → Finset (Gadget V)}
    {j i : Fin t} {H : Finset (Gadget V)}
    (hdisj : Disjoint H (G i))
    (hq : ∀ q : (Fin k → ZMod p) ⧸ gadgetSeqStab w G i,
      (∃ R ≤ (H.val.map (Gadget.val w)).map (gadgetSeqStab w G i).mkQ, R.sum = q) ↔
      (∃ R ≤ (gadgetSeqVals w G j).map (gadgetSeqStab w G i).mkQ, R.sum = q)) :
    (gadgetSeqVals w G j).subsumFinset ⊆ ((H ∪ G i).val.map (Gadget.val w)).subsumFinset := by
  intro u hu
  obtain ⟨R, hRle, rfl⟩ := Multiset.mem_subsumFinset.mp hu
  set τ := (gadgetSeqStab w G i).mkQ
  have hτex : ∃ Q ≤ (H.val.map (Gadget.val w)).map τ, Q.sum = τ R.sum :=
    (hq (τ R.sum)).mpr ⟨R.map τ, Multiset.map_le_map hRle, by rw [map_multiset_sum]⟩
  obtain ⟨Q, hQle, hQsum⟩ := hτex
  obtain ⟨Q₀, hQ₀le, rfl⟩ := exists_le_of_le_map τ hQle
  have hker : R.sum - Q₀.sum ∈ gadgetSeqStab w G i := by
    rw [← Submodule.ker_mkQ (gadgetSeqStab w G i), LinearMap.mem_ker, map_sub]
    change τ R.sum - τ Q₀.sum = 0
    rw [map_multiset_sum τ Q₀, hQsum, sub_self]
  rw [gadgetSeqStab_def, mem_sumsetStabilizerSubmodule] at hker
  have hdiff : R.sum - Q₀.sum ∈ (gadgetSeqVals w G i).subsumFinset :=
    mem_subsumFinset_of_mem_sumsetStabilizer hker
  obtain ⟨T, hTle, hTsum⟩ := Multiset.mem_subsumFinset.mp hdiff
  rw [gadgetSeqVals_def] at hTle
  rw [Multiset.mem_subsumFinset]
  refine ⟨Q₀ + T, ?_, ?_⟩
  · rw [union_val_of_disjoint hdisj, Multiset.map_add]
    exact add_le_add hQ₀le hTle
  · rw [Multiset.sum_add, hTsum]
    abel

/-- The bad vertex set $Z = \{v_0\} \cup \bigcup_{j < m - 2} (V(\mathcal{X}_j) \cup
V(\mathcal{Y}_j))$ used in Claims `cl:z-size` and `cl:Z-edges`. -/
def badVerts [DecidableEq V] {t : ℕ} (v₀ : V) (m : ℕ)
    (X Y : Fin t → Finset (Gadget V)) : Finset V :=
  insert v₀ ((Finset.univ.filter fun j : Fin t ↦ j.val < m - 2).biUnion fun j ↦
    (X j).biUnion Gadget.verts ∪ (Y j).biUnion Gadget.verts)

lemma badVerts_def [DecidableEq V] {t : ℕ} (v₀ : V) (m : ℕ)
    (X Y : Fin t → Finset (Gadget V)) :
    badVerts v₀ m X Y =
      insert v₀ ((Finset.univ.filter fun j : Fin t ↦ j.val < m - 2).biUnion fun j ↦
        (X j).biUnion Gadget.verts ∪ (Y j).biUnion Gadget.verts) := by rfl

/-- Claim `cl:z-size`: $|Z| \le 6m \cdot h_p(k - d_m)$. -/
theorem card_badVerts_le [DecidableEq V] {p k t : ℕ} [Fact p.Prime]
    {w : V → V → Fin k → ZMod p} {G : Fin t → Finset (Gadget V)}
    (hG : GadgetSeqValid G) {v₀ : V} {m : ℕ} (hm3 : 3 ≤ m) (hmt : m ≤ t)
    (hd_le : gadgetSeqDim w G ⟨m - 1, by omega⟩ ≤ gadgetSeqDim w G ⟨m - 2, by omega⟩)
    (hd_lt : gadgetSeqDim w G ⟨m - 1, by omega⟩ < k)
    {X Y : Fin t → Finset (Gadget V)}
    (hXsub : ∀ j : Fin t, j.val < m - 2 → X j ⊆ G j)
    (hYsub : ∀ j : Fin t, j.val < m - 2 → Y j ⊆ G j)
    (hXred : ∀ j : Fin t, j.val < m - 2 →
      IsReduced (((X j).val.map (Gadget.val w)).map
        (gadgetSeqStab w G ⟨m - 1, by omega⟩).mkQ))
    (hYred : ∀ j : Fin t, j.val < m - 2 →
      IsReduced (((Y j).val.map (Gadget.val w)).map
        (gadgetSeqStab w G ⟨m - 2, by omega⟩).mkQ)) :
    (badVerts v₀ m X Y).card ≤ 6 * m * hp p (k - gadgetSeqDim w G ⟨m - 1, by omega⟩) := by
  set i₁ : Fin t := ⟨m - 2, by omega⟩
  set i₂ : Fin t := ⟨m - 1, by omega⟩
  have hfinrank_q : ∀ i : Fin t,
      Module.finrank (ZMod p) ((Fin k → ZMod p) ⧸ gadgetSeqStab w G i) =
        k - gadgetSeqDim w G i := by
    intro i
    have hsum := Submodule.finrank_quotient_add_finrank (gadgetSeqStab w G i)
    rw [Module.finrank_fin_fun, ← gadgetSeqDim_def] at hsum
    omega
  have hXcard : ∀ j : Fin t, j.val < m - 2 → (X j).card ≤ hp p (k - gadgetSeqDim w G i₂) := by
    intro j hj
    have hle := (hXred j hj).card_le_hp_of_finiteDimensional (p := p)
    rw [hfinrank_q i₂] at hle
    simpa using hle
  have hYcard : ∀ j : Fin t, j.val < m - 2 → (Y j).card ≤ hp p (k - gadgetSeqDim w G i₂) := by
    intro j hj
    have hle := (hYred j hj).card_le_hp_of_finiteDimensional (p := p)
    rw [hfinrank_q i₁] at hle
    have hmono : hp p (k - gadgetSeqDim w G i₁) ≤ hp p (k - gadgetSeqDim w G i₂) :=
      hp_mono (by omega)
    exact (by simpa using hle : (Y j).card ≤ _).trans hmono
  set S : Finset (Fin t) := Finset.univ.filter fun j : Fin t ↦ j.val < m - 2
  have hScard : S.card = m - 2 := by
    let e : Fin (m - 2) ↪ Fin t :=
      ⟨fun j ↦ ⟨j.val, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hSeq : S = Finset.univ.map e := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      constructor
      · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
      · rintro ⟨a, rfl⟩; exact a.isLt
    rw [hSeq, Finset.card_map, Finset.card_fin]
  have hterm : ∀ j ∈ S,
      ((X j).biUnion Gadget.verts ∪ (Y j).biUnion Gadget.verts).card ≤
        6 * hp p (k - gadgetSeqDim w G i₂) := by
    intro j hj
    have hjlt : j.val < m - 2 := (Finset.mem_filter.mp hj).2
    have h1 := Finset.card_union_le ((X j).biUnion Gadget.verts) ((Y j).biUnion Gadget.verts)
    have h2 := card_biUnion_verts_le hG (hXsub j hjlt)
    have h3 := card_biUnion_verts_le hG (hYsub j hjlt)
    have h4 := hXcard j hjlt
    have h5 := hYcard j hjlt
    omega
  have hbi : (S.biUnion fun j ↦ (X j).biUnion Gadget.verts ∪ (Y j).biUnion Gadget.verts).card ≤
      (m - 2) * (6 * hp p (k - gadgetSeqDim w G i₂)) := by
    calc (S.biUnion fun j ↦ (X j).biUnion Gadget.verts ∪ (Y j).biUnion Gadget.verts).card
        ≤ ∑ j ∈ S, ((X j).biUnion Gadget.verts ∪ (Y j).biUnion Gadget.verts).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ S, (6 * hp p (k - gadgetSeqDim w G i₂)) := Finset.sum_le_sum hterm
      _ = S.card * (6 * hp p (k - gadgetSeqDim w G i₂)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (m - 2) * (6 * hp p (k - gadgetSeqDim w G i₂)) := by rw [hScard]
  have hZle : (badVerts v₀ m X Y).card ≤
      1 + (m - 2) * (6 * hp p (k - gadgetSeqDim w G i₂)) := by
    rw [badVerts_def]
    change (insert v₀ (S.biUnion fun j ↦
      (X j).biUnion Gadget.verts ∪ (Y j).biUnion Gadget.verts)).card ≤ _
    exact (Finset.card_insert_le _ _).trans (by omega)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hhp_pos : 1 ≤ hp p (k - gadgetSeqDim w G i₂) := by
    have hge := hp_ge_mul_pred p (k - gadgetSeqDim w G i₂)
    have h1 : 1 ≤ k - gadgetSeqDim w G i₂ := by omega
    have h2 : 1 ≤ p - 1 := by omega
    have h3 : 1 * 1 ≤ (k - gadgetSeqDim w G i₂) * (p - 1) := Nat.mul_le_mul h1 h2
    omega
  have hmul : 6 * m = 6 * (m - 2) + 12 := by omega
  nlinarith

/-- Claim `cl:Z-edges`: every directed edge `(x, y)` with neither endpoint in `badVerts v₀ m X Y`
has weight in the stabilizer subspace $B_{m-2}$ (`gadgetSeqStab w G ⟨m - 3, _⟩`). -/
theorem edge_weight_mem_stab_of_notMem_badVerts [DecidableEq V] {p k t : ℕ} [Fact p.Prime]
    {w : V → V → Fin k → ZMod p} {G : Fin t → Finset (Gadget V)}
    (hG : IsUseful w G) {v₀ : V} (hv₀ : ∀ j : Fin t, v₀ ∉ gadgetSeqVerts G j)
    (hw₀ : ∀ u : V, u ≠ v₀ → w v₀ u = 0)
    {m : ℕ} (hm3 : 3 ≤ m) (hmt : m ≤ t)
    {X Y : Fin t → Finset (Gadget V)}
    (hXsub : ∀ j : Fin t, j.val < m - 2 → X j ⊆ G j)
    (hYsub : ∀ j : Fin t, j.val < m - 2 → Y j ⊆ G j)
    (hXeq : ∀ j : Fin t, j.val < m - 2 →
      ∀ q : (Fin k → ZMod p) ⧸ gadgetSeqStab w G ⟨m - 1, by omega⟩,
        (∃ R : Multiset _,
          R ≤ ((X j).val.map (Gadget.val w)).map (gadgetSeqStab w G ⟨m - 1, by omega⟩).mkQ ∧
          R.sum = q) ↔
        (∃ R : Multiset _,
          R ≤ (gadgetSeqVals w G j).map (gadgetSeqStab w G ⟨m - 1, by omega⟩).mkQ ∧
          R.sum = q))
    (hYeq : ∀ j : Fin t, j.val < m - 2 →
      ∀ q : (Fin k → ZMod p) ⧸ gadgetSeqStab w G ⟨m - 2, by omega⟩,
        (∃ R : Multiset _,
          R ≤ ((Y j).val.map (Gadget.val w)).map (gadgetSeqStab w G ⟨m - 2, by omega⟩).mkQ ∧
          R.sum = q) ↔
        (∃ R : Multiset _,
          R ≤ (gadgetSeqVals w G j).map (gadgetSeqStab w G ⟨m - 2, by omega⟩).mkQ ∧
          R.sum = q))
    {x y : V} (hxy : x ≠ y)
    (hxZ : x ∉ badVerts v₀ m X Y) (hyZ : y ∉ badVerts v₀ m X Y) :
    w x y ∈ gadgetSeqStab w G ⟨m - 3, by omega⟩ := by
  classical
  rw [isUseful_def] at hG
  obtain ⟨hGvalid, hGmax⟩ := hG
  set i₀ : Fin t := ⟨m - 3, by omega⟩
  set i₁ : Fin t := ⟨m - 2, by omega⟩
  set i₂ : Fin t := ⟨m - 1, by omega⟩
  by_contra hnot
  have hxv₀ : v₀ ≠ x := fun h ↦ hxZ (by rw [badVerts_def, ← h]; exact Finset.mem_insert_self _ _)
  have hyv₀ : v₀ ≠ y := fun h ↦ hyZ (by rw [badVerts_def, ← h]; exact Finset.mem_insert_self _ _)
  let g₀ : Gadget V := triangleGadget hxv₀ hxy hyv₀
  have hg₀_val : g₀.val w = w x y := by
    rw [triangleGadget_val, hw₀ x hxv₀.symm, hw₀ y hyv₀.symm]
    abel
  have hnot_stab : w x y ∉ sumsetStabilizer (gadgetSeqVals w G i₀) := by
    rwa [gadgetSeqStab_def, mem_sumsetStabilizerSubmodule] at hnot
  let loc : V → ℕ := fun z ↦
    if h : ∃ j : Fin t, j.val < m ∧ z ∈ gadgetSeqVerts G j then (Classical.choose h).val else m
  have hloc_iff : ∀ (z : V) (j : Fin t), j.val < m → (z ∈ gadgetSeqVerts G j ↔ loc z = j.val) := by
    intro z j hj
    dsimp only [loc]
    split_ifs with hex
    · set j' := Classical.choose hex
      have hj' := Classical.choose_spec hex
      constructor
      · intro hz
        by_contra hne
        have hjj' : j ≠ j' := fun h ↦ hne (congrArg Fin.val h.symm)
        exact Finset.disjoint_left.mp (hGvalid.disjoint_gadgetSeqVerts hjj') hz hj'.2
      · intro heq
        have hjj' : j' = j := Fin.ext heq
        exact hjj' ▸ hj'.2
    · constructor
      · intro hz; exact absurd ⟨j, hj, hz⟩ hex
      · intro heq; omega
  set a := min (loc x) (loc y)
  set b := max (loc x) (loc y)
  have hab : a ≤ b := min_le_max
  have hloc_ab : ∀ z, (z = x ∨ z = y) → loc z = a ∨ loc z = b := by
    intro z hz
    rcases hz with hzx | hzy
    · rw [hzx]
      rcases le_total (loc x) (loc y) with hle | hle
      · exact Or.inl (min_eq_left hle).symm
      · exact Or.inr (max_eq_left hle).symm
    · rw [hzy]
      rcases le_total (loc x) (loc y) with hle | hle
      · exact Or.inr (max_eq_right hle).symm
      · exact Or.inl (min_eq_right hle).symm
  let m' : Fin t := if b = m - 2 then i₂ else i₁
  let m'' : Fin t := if b = m - 2 then i₁ else i₂
  have hm'_ge : m - 2 ≤ m'.val := by dsimp only [m']; split_ifs <;> simp [i₁, i₂]; omega
  have hm''_ge : m - 2 ≤ m''.val := by dsimp only [m'']; split_ifs <;> simp [i₁, i₂]; omega
  have hm'_lt : m'.val < m := by dsimp only [m']; split_ifs <;> simp [i₁, i₂] <;> omega
  have hm''_lt : m''.val < m := by dsimp only [m'']; split_ifs <;> simp [i₁, i₂] <;> omega
  have hm'_ne_m'' : m' ≠ m'' := by
    dsimp only [m', m'']
    split_ifs <;> intro h <;> have hval := congrArg Fin.val h <;> simp [i₁, i₂] at hval <;> omega
  have hm'_ne_b : m'.val ≠ b := by
    dsimp only [m']
    split_ifs with hb
    · simp only [i₂]; omega
    · simp only [i₁]; exact Ne.symm hb
  let G' : Fin t → Finset (Gadget V) := fun j ↦
    if j.val < m - 2 then
      if j.val = a then X j ∪ Y j ∪ G m'
      else if j.val = b then X j ∪ Y j ∪ G m''
      else G j
    else ∅
  let G'' : Fin t → Finset (Gadget V) := fun j ↦
    if j = i₀ then insert g₀ (G' j) else G' j
  have hmemG' : ∀ {j : Fin t} {g : Gadget V}, g ∈ G' j →
      j.val < m - 2 ∧
        ((g ∈ G j ∧ (j.val = a ∨ j.val = b → g ∈ X j ∪ Y j)) ∨
         (j.val = a ∧ g ∈ G m') ∨
         (j.val = b ∧ j.val ≠ a ∧ g ∈ G m'')) := by
    intro j g hg
    dsimp only [G'] at hg
    split_ifs at hg with hj hja hjb
    · refine ⟨hj, ?_⟩
      rcases Finset.mem_union.mp hg with hXY | hGm
      · refine Or.inl ⟨?_, fun _ ↦ hXY⟩
        rcases Finset.mem_union.mp hXY with hX | hY
        · exact hXsub j hj hX
        · exact hYsub j hj hY
      · exact Or.inr (Or.inl ⟨hja, hGm⟩)
    · refine ⟨hj, ?_⟩
      rcases Finset.mem_union.mp hg with hXY | hGm
      · refine Or.inl ⟨?_, fun _ ↦ hXY⟩
        rcases Finset.mem_union.mp hXY with hX | hY
        · exact hXsub j hj hX
        · exact hYsub j hj hY
      · exact Or.inr (Or.inr ⟨hjb, hja, hGm⟩)
    · exact ⟨hj, Or.inl ⟨hg, fun h ↦ h.elim (fun h' ↦ absurd h' hja) (fun h' ↦ absurd h' hjb)⟩⟩
    · exact absurd hg (Finset.notMem_empty g)
  have hG'_disj : ∀ {j₁ j₂ : Fin t} {g₁ g₂ : Gadget V},
      g₁ ∈ G' j₁ → g₂ ∈ G' j₂ → (j₁ ≠ j₂ ∨ g₁ ≠ g₂) → Disjoint g₁.verts g₂.verts := by
    intro j₁ j₂ g₁ g₂ hg₁ hg₂ hne
    obtain ⟨hj₁, h1⟩ := hmemG' hg₁
    obtain ⟨hj₂, h2⟩ := hmemG' hg₂
    rcases h1 with ⟨h1G, _⟩ | ⟨h1a, h1m⟩ | ⟨h1b, h1na, h1m⟩ <;>
      rcases h2 with ⟨h2G, _⟩ | ⟨h2a, h2m⟩ | ⟨h2b, h2na, h2m⟩
    · exact hGvalid.disjoint_verts h1G h2G hne
    · exact hGvalid.disjoint_verts h1G h2m (Or.inl fun heq ↦ by rw [heq] at hj₁; omega)
    · exact hGvalid.disjoint_verts h1G h2m (Or.inl fun heq ↦ by rw [heq] at hj₁; omega)
    · exact hGvalid.disjoint_verts h1m h2G (Or.inl fun heq ↦ by rw [← heq] at hj₂; omega)
    · have hj_eq : j₁ = j₂ := Fin.ext (h1a.trans h2a.symm)
      exact hGvalid.disjoint_verts h1m h2m (Or.inr (hne.resolve_left (not_not.mpr hj_eq)))
    · exact hGvalid.disjoint_verts h1m h2m (Or.inl hm'_ne_m'')
    · exact hGvalid.disjoint_verts h1m h2G (Or.inl fun heq ↦ by rw [← heq] at hj₂; omega)
    · exact hGvalid.disjoint_verts h1m h2m (Or.inl hm'_ne_m''.symm)
    · have hj_eq : j₁ = j₂ := Fin.ext (h1b.trans h2b.symm)
      exact hGvalid.disjoint_verts h1m h2m (Or.inr (hne.resolve_left (not_not.mpr hj_eq)))
  have hmem_verts : ∀ {l : Fin t} {g : Gadget V} {z : V},
      g ∈ G l → z ∈ g.verts → z ∈ gadgetSeqVerts G l := fun {_ g _} hg hzg ↦ by
    rw [gadgetSeqVerts_def]
    exact Finset.mem_biUnion.mpr ⟨g, hg, hzg⟩
  have hg₀_disj : ∀ {j : Fin t} {g : Gadget V}, g ∈ G' j → Disjoint g₀.verts g.verts := by
    intro j g hg
    obtain ⟨hj, hcase⟩ := hmemG' hg
    rw [triangleGadget_verts, Finset.disjoint_left]
    intro z hz hzg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | hzxy
    · rcases hcase with ⟨hgG, _⟩ | ⟨_, hgG⟩ | ⟨_, _, hgG⟩
      · exact hv₀ j (hmem_verts hgG hzg)
      · exact hv₀ m' (hmem_verts hgG hzg)
      · exact hv₀ m'' (hmem_verts hgG hzg)
    · have hz_notZ : z ∉ badVerts v₀ m X Y := hzxy.elim (fun h ↦ h ▸ hxZ) (fun h ↦ h ▸ hyZ)
      have hz_loc : loc z = a ∨ loc z = b := hloc_ab z hzxy
      rcases hcase with ⟨hgG, hXY⟩ | ⟨hja, hgG⟩ | ⟨hjb, _, hgG⟩
      · have hloc_j : loc z = j.val := (hloc_iff z j (by omega)).mp (hmem_verts hgG hzg)
        have hjab : j.val = a ∨ j.val = b := by rwa [← hloc_j]
        have hgXY : g ∈ X j ∪ Y j := hXY hjab
        apply hz_notZ
        rw [badVerts_def]
        refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, ?_⟩)
        rcases Finset.mem_union.mp hgXY with hgX | hgY
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨g, hgX, hzg⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hgY, hzg⟩)
      · have hloc_m' : loc z = m'.val := (hloc_iff z m' hm'_lt).mp (hmem_verts hgG hzg)
        rw [hloc_m'] at hz_loc
        rcases hz_loc with heq | heq
        · omega
        · exact hm'_ne_b heq
      · have hloc_m'' : loc z = m''.val := (hloc_iff z m'' hm''_lt).mp (hmem_verts hgG hzg)
        rw [hloc_m''] at hz_loc
        rcases hz_loc with heq | heq <;> omega
  have hg₀_notMem : g₀ ∉ G' i₀ := fun h ↦ by
    have hmem : v₀ ∈ g₀.verts := by rw [triangleGadget_verts]; exact Finset.mem_insert_self _ _
    exact Finset.disjoint_left.mp (hg₀_disj h) hmem hmem
  have hmemG'' : ∀ {j : Fin t} {g : Gadget V}, g ∈ G'' j → g ∈ G' j ∨ (j = i₀ ∧ g = g₀) := by
    intro j g hg
    dsimp only [G''] at hg
    split_ifs at hg with hji
    · rcases Finset.mem_insert.mp hg with rfl | hg'
      · exact Or.inr ⟨hji, rfl⟩
      · exact Or.inl hg'
    · exact Or.inl hg
  have hG''valid : GadgetSeqValid G'' := by
    rw [gadgetSeqValid_iff]
    have hdisj_verts : ∀ j₁ j₂ : Fin t, ∀ g₁ ∈ G'' j₁, ∀ g₂ ∈ G'' j₂,
        (j₁ ≠ j₂ ∨ g₁ ≠ g₂) → Disjoint g₁.verts g₂.verts := by
      intro j₁ j₂ g₁ hg₁ g₂ hg₂ hne
      rcases hmemG'' hg₁ with h1 | ⟨rfl, rfl⟩ <;> rcases hmemG'' hg₂ with h2 | ⟨rfl, rfl⟩
      · exact hG'_disj h1 h2 hne
      · exact (hg₀_disj h1).symm
      · exact hg₀_disj h2
      · exact absurd rfl (hne.resolve_left (not_not.mpr rfl))
    refine ⟨⟨fun j₁ j₂ hjne ↦ Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦ ?_, hdisj_verts⟩,
      fun j g hg ↦ ?_⟩
    · have hne_v : g.u ∈ g.verts := by
        rw [Gadget.verts_def]
        exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_of_head? g.hP.head?_eq))
      exact Finset.disjoint_left.mp (hdisj_verts j₁ j₂ g hg₁ g hg₂ (Or.inl hjne)) hne_v hne_v
    · rcases hmemG'' hg with hg' | ⟨_, rfl⟩
      · obtain ⟨_, hcase⟩ := hmemG' hg'
        rcases hcase with ⟨hG', _⟩ | ⟨_, hG'⟩ | ⟨_, _, hG'⟩ <;>
          exact hGvalid.card_verts_eq_three hG'
      · exact triangleGadget_card_verts hxv₀ hxy hyv₀
  have hsub_union : ∀ (j : Fin t) (hj : j.val < m - 2) (l : Fin t), (l = i₁ ∨ l = i₂) →
      (gadgetSeqVals w G j).subsumFinset ⊆
        ((X j ∪ Y j ∪ G l).val.map (Gadget.val w)).subsumFinset := by
    intro j hj l hl
    rcases hl with rfl | rfl
    · have hdisj : Disjoint (Y j) (G i₁) :=
        (hGvalid.pairwise_disjoint (fun h ↦ by
          have := congrArg Fin.val h; simp [i₁] at this; omega))
          |>.mono_left (hYsub j hj)
      have h1 := subsumFinset_subset_union_of_quotient_eq hdisj (hYeq j hj)
      have h2 : (Y j ∪ G i₁).val.map (Gadget.val w) ≤ (X j ∪ Y j ∪ G i₁).val.map (Gadget.val w) :=
        Multiset.map_le_map (Finset.val_le_iff.mpr
          (Finset.union_subset_union_left Finset.subset_union_right))
      exact h1.trans (Multiset.subsumFinset_mono h2)
    · have hdisj : Disjoint (X j) (G i₂) :=
        (hGvalid.pairwise_disjoint (fun h ↦ by
          have := congrArg Fin.val h; simp [i₂] at this; omega))
          |>.mono_left (hXsub j hj)
      have h1 := subsumFinset_subset_union_of_quotient_eq hdisj (hXeq j hj)
      have h2 : (X j ∪ G i₂).val.map (Gadget.val w) ≤ (X j ∪ Y j ∪ G i₂).val.map (Gadget.val w) :=
        Multiset.map_le_map (Finset.val_le_iff.mpr
          (Finset.union_subset_union_left Finset.subset_union_left))
      exact h1.trans (Multiset.subsumFinset_mono h2)
  have hm'_cases : m' = i₁ ∨ m' = i₂ := by dsimp only [m']; split_ifs <;> simp
  have hm''_cases : m'' = i₁ ∨ m'' = i₂ := by dsimp only [m'']; split_ifs <;> simp
  have hsubG' : ∀ j : Fin t, j.val < m - 2 →
      (gadgetSeqVals w G j).subsumFinset ⊆ (gadgetSeqVals w G' j).subsumFinset := by
    intro j hj
    rw [gadgetSeqVals_def w G' j]
    dsimp only [G']
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    split_ifs
    · exact hsub_union j hj m' hm'_cases
    · exact hsub_union j hj m'' hm''_cases
    · rw [← gadgetSeqVals_def]
  have hle_prefix : ∀ j : Fin t, j < i₀ →
      (gadgetSeqVals w G j).subsumFinset.card ≤ (gadgetSeqVals w G'' j).subsumFinset.card := by
    intro j hj
    have hjlt : j.val < m - 2 := by
      have : j.val < i₀.val := hj
      simp only [i₀] at this
      omega
    have hG''j : G'' j = G' j := by
      dsimp only [G'']
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hj)
    rw [gadgetSeqVals_def w G'' j, hG''j, ← gadgetSeqVals_def]
    exact Finset.card_le_card (hsubG' j hjlt)
  have hlt_i₀ :
      (gadgetSeqVals w G i₀).subsumFinset.card < (gadgetSeqVals w G'' i₀).subsumFinset.card := by
    have hG''i₀ : G'' i₀ = insert g₀ (G' i₀) := by simp [G'']
    have hvals'' : gadgetSeqVals w G'' i₀ = w x y ::ₘ gadgetSeqVals w G' i₀ := by
      rw [gadgetSeqVals_def, hG''i₀, Finset.insert_val_of_notMem hg₀_notMem,
        Multiset.map_cons, hg₀_val, gadgetSeqVals_def]
    rw [hvals'']
    have hlt1 := card_subsumFinset_lt_cons_of_notMem_sumsetStabilizer hnot_stab
    have hsub1 : (gadgetSeqVals w G i₀).subsumFinset ⊆ (gadgetSeqVals w G' i₀).subsumFinset :=
      hsubG' i₀ (by simp [i₀]; omega)
    have hle2 := Finset.card_le_card (subsumFinset_cons_mono hsub1 (w x y))
    exact lt_of_lt_of_le hlt1 hle2
  have hlex : List.Lex (· < ·) (gadgetSeqProfile w G) (gadgetSeqProfile w G'') := by
    rw [lex_gadgetSeqProfile_iff]
    exact exists_lex_of_le_of_lt hle_prefix hlt_i₀
  exact hGmax G'' hG''valid hlex

/-- Combined form of Claims `cl:z-size` and `cl:Z-edges`: there exists a vertex set `Z` of size
at most $6m \cdot h_p(k - d_m)$ such that every edge outside `Z` has weight in $B_{m-2}$. -/
theorem exists_badSet_card_and_edges [DecidableEq V] {p k t : ℕ} [Fact p.Prime]
    {w : V → V → Fin k → ZMod p} {G : Fin t → Finset (Gadget V)}
    (hG : IsUseful w G) {v₀ : V} (hv₀ : ∀ j : Fin t, v₀ ∉ gadgetSeqVerts G j)
    (hw₀ : ∀ u : V, u ≠ v₀ → w v₀ u = 0)
    {m : ℕ} (hm3 : 3 ≤ m) (hmt : m ≤ t)
    (hd_lt : gadgetSeqDim w G ⟨m - 1, by omega⟩ < k) :
    ∃ Z : Finset V,
      Z.card ≤ 6 * m * hp p (k - gadgetSeqDim w G ⟨m - 1, by omega⟩) ∧
      ∀ x y : V, x ≠ y → x ∉ Z → y ∉ Z → w x y ∈ gadgetSeqStab w G ⟨m - 3, by omega⟩ := by
  classical
  have hGvalid : GadgetSeqValid G := (isUseful_def w G ▸ hG).1
  set i₁ : Fin t := ⟨m - 2, by omega⟩
  set i₂ : Fin t := ⟨m - 1, by omega⟩
  have hXex : ∀ j : Fin t, ∃ H ⊆ G j,
      IsReduced (H.val.map ((gadgetSeqStab w G i₂).mkQ ∘ Gadget.val w)) ∧
      (H.val.map ((gadgetSeqStab w G i₂).mkQ ∘ Gadget.val w)).subsumFinset =
        ((G j).val.map ((gadgetSeqStab w G i₂).mkQ ∘ Gadget.val w)).subsumFinset :=
    fun j ↦ exists_subset_isReduced_map_subsumFinset_eq _ (G j)
  have hYex : ∀ j : Fin t, ∃ H ⊆ G j,
      IsReduced (H.val.map ((gadgetSeqStab w G i₁).mkQ ∘ Gadget.val w)) ∧
      (H.val.map ((gadgetSeqStab w G i₁).mkQ ∘ Gadget.val w)).subsumFinset =
        ((G j).val.map ((gadgetSeqStab w G i₁).mkQ ∘ Gadget.val w)).subsumFinset :=
    fun j ↦ exists_subset_isReduced_map_subsumFinset_eq _ (G j)
  let X : Fin t → Finset (Gadget V) := fun j ↦ Classical.choose (hXex j)
  let Y : Fin t → Finset (Gadget V) := fun j ↦ Classical.choose (hYex j)
  have hXspec : ∀ j : Fin t, X j ⊆ G j ∧
      IsReduced (((X j).val.map (Gadget.val w)).map (gadgetSeqStab w G i₂).mkQ) ∧
      ∀ q, (∃ R ≤ ((X j).val.map (Gadget.val w)).map (gadgetSeqStab w G i₂).mkQ, R.sum = q) ↔
        (∃ R ≤ (gadgetSeqVals w G j).map (gadgetSeqStab w G i₂).mkQ, R.sum = q) := by
    intro j
    have hs := Classical.choose_spec (hXex j)
    refine ⟨hs.1, by simpa [Multiset.map_map] using hs.2.1, fun q ↦ ?_⟩
    have hmem := Finset.ext_iff.mp hs.2.2 q
    simpa [gadgetSeqVals_def, Multiset.mem_subsumFinset, Multiset.map_map] using hmem
  have hYspec : ∀ j : Fin t, Y j ⊆ G j ∧
      IsReduced (((Y j).val.map (Gadget.val w)).map (gadgetSeqStab w G i₁).mkQ) ∧
      ∀ q, (∃ R ≤ ((Y j).val.map (Gadget.val w)).map (gadgetSeqStab w G i₁).mkQ, R.sum = q) ↔
        (∃ R ≤ (gadgetSeqVals w G j).map (gadgetSeqStab w G i₁).mkQ, R.sum = q) := by
    intro j
    have hs := Classical.choose_spec (hYex j)
    refine ⟨hs.1, by simpa [Multiset.map_map] using hs.2.1, fun q ↦ ?_⟩
    have hmem := Finset.ext_iff.mp hs.2.2 q
    simpa [gadgetSeqVals_def, Multiset.mem_subsumFinset, Multiset.map_map] using hmem
  have hd_le : gadgetSeqDim w G i₂ ≤ gadgetSeqDim w G i₁ :=
    useful_dim_antitone hG hv₀ hw₀ (show i₁ ≤ i₂ by simp [i₁, i₂, Fin.le_def]; omega)
  refine ⟨badVerts v₀ m X Y, ?_, ?_⟩
  · exact card_badVerts_le hGvalid hm3 hmt hd_le hd_lt
      (fun j _ ↦ (hXspec j).1) (fun j _ ↦ (hYspec j).1)
      (fun j _ ↦ (hXspec j).2.1) (fun j _ ↦ (hYspec j).2.1)
  · intro x y hxy hxZ hyZ
    exact edge_weight_mem_stab_of_notMem_badVerts hG hv₀ hw₀ hm3 hmt
      (fun j _ ↦ (hXspec j).1) (fun j _ ↦ (hYspec j).1)
      (fun j _ ↦ (hXspec j).2.2) (fun j _ ↦ (hYspec j).2.2) hxy hxZ hyZ

end BadVertexSet

section MainTheorems

private lemma isUsefulReduced_of_val_eq {V A : Type*} [DecidableEq V] [AddCommGroup A]
    [DecidableEq A] {t : ℕ} {w w' : V → V → A} {G : Fin t → Finset (Gadget V)}
    (hG : IsUsefulReduced w G) (hval : ∀ g : Gadget V, g.val w' = g.val w) :
    IsUsefulReduced w' G := by
  rw [isUsefulReduced_def, isUseful_def] at hG ⊢
  have hvals : ∀ G' : Fin t → Finset (Gadget V), ∀ i : Fin t,
      gadgetSeqVals w' G' i = gadgetSeqVals w G' i := by
    intro G' i
    simp only [gadgetSeqVals_def]
    exact Multiset.map_congr rfl fun g _ ↦ hval g
  have hprof : ∀ G' : Fin t → Finset (Gadget V),
      gadgetSeqProfile w' G' = gadgetSeqProfile w G' := by
    intro G'
    simp only [gadgetSeqProfile_def, hvals]
  refine ⟨⟨hG.1.1, fun G' hG' ↦ ?_⟩, fun i ↦ ?_⟩
  · rw [hprof G, hprof G']
    exact hG.1.2 G' hG'
  · rw [hvals G i]
    exact hG.2 i

private lemma card_sdiff_lt_fp_of_edges_in_stab {V : Type*} [Fintype V] [DecidableEq V]
    {p k : ℕ} [Fact p.Prime] {w : V → V → Fin k → ZMod p}
    (hw : ¬ HasZeroSumCycle w) {B : Submodule (ZMod p) (Fin k → ZMod p)} {Z : Finset V}
    (hedges : ∀ x y : V, x ≠ y → x ∉ Z → y ∉ Z → w x y ∈ B) :
    (Finset.univ \ Z).card < fp p (Module.finrank (ZMod p) B) := by
  classical
  set d := Module.finrank (ZMod p) B
  set R : Finset V := Finset.univ \ Z
  by_contra hge
  push Not at hge
  let eB : B ≃ₗ[ZMod p] (Fin d → ZMod p) := (Module.finBasis (ZMod p) B).equivFun
  have hnum : zeroSumCycleNum B = fp p d := by
    rw [fp_def]
    exact zeroSumCycleNum_congr eB.toAddEquiv
  have hprop : HasZeroSumCycleProp B (zeroSumCycleNum B) :=
    hasZeroSumCycleProp_zeroSumCycleNum (exists_hasZeroSumCycleProp B)
  have hpropR : HasZeroSumCycleProp B R.card := hprop.mono (hnum.symm ▸ hge)
  let wB : {x : V // x ∈ R} → {x : V // x ∈ R} → B := fun x y ↦
    if h : x.val = y.val then 0
    else ⟨w x.val y.val, hedges x.val y.val h
      (Finset.mem_sdiff.mp x.prop).2 (Finset.mem_sdiff.mp y.prop).2⟩
  have hcycB : HasZeroSumCycle wB :=
    (hasZeroSumCycleProp_iff_forall_fintype B R.card).mp hpropR {x : V // x ∈ R}
      (Fintype.card_coe R) wB
  obtain ⟨C, hC, hCwt⟩ := (hasZeroSumCycle_iff wB).mp hcycB
  have hCwt' : cycleWeight (fun x y : {x : V // x ∈ R} ↦ w x.val y.val) C = 0 := by
    have hcongr : cycleWeight (fun x y : {x : V // x ∈ R} ↦ w x.val y.val) C =
        cycleWeight (fun x y : {x : V // x ∈ R} ↦ B.subtype (wB x y)) C := by
      refine cycleWeight_congr (fun x _ y _ hxy ↦ ?_) hC
      simp [wB, hxy]
    rw [hcongr]
    have hhom : cycleWeight (fun x y : {x : V // x ∈ R} ↦ B.subtype (wB x y)) C =
        B.subtype (cycleWeight wB C) := by
      simp only [cycleWeight_def, map_list_sum, List.map_map, Function.comp_def]
    rw [hhom, hCwt, map_zero]
  exact hw (HasZeroSumCycle.of_injective Subtype.val_injective
    ((hasZeroSumCycle_iff _).mpr ⟨C, hC, hCwt'⟩))

/-- Lemma `lem:step`: for every prime $p$ and integer $k \ge 1$,
$f_p(k) \le 60 \log_2(2k) \cdot h_p(10k)$. -/
theorem fp_le_step {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    (fp p k : ℝ) ≤ 60 * Real.logb 2 (2 * (k : ℝ)) * (hp p (10 * k) : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hfp1 : (fp p 1 : ℝ) ≤ 6 * (p : ℝ) := by exact_mod_cast fp_one_le p
      have hhp10 : 10 * (p - 1) ≤ hp p 10 := hp_ge_mul_pred p 10
      have hhp10_real : 10 * ((p : ℝ) - 1) ≤ (hp p 10 : ℝ) := by
        have h1 : ((10 * (p - 1) : ℕ) : ℝ) ≤ (hp p 10 : ℝ) := by exact_mod_cast hhp10
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h1
        simpa using h1
      have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hlog2 : Real.logb 2 (2 * ((1 : ℕ) : ℝ)) = 1 := by
        simp [Real.logb_self_eq_one]
      rw [hlog2, mul_one, mul_one]
      linarith
    have hk_ge2 : 2 ≤ k := hk2
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
    have hlog2_eq : Real.logb 2 (2 * (k : ℝ)) = 1 + Real.logb 2 (k : ℝ) := by
      rw [Real.logb_mul (by norm_num) (by linarith),
        Real.logb_self_eq_one (by norm_num)]
    have hlogk_ge1 : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hk_real
    have hlog2k_ge2 : (2 : ℝ) ≤ Real.logb 2 (2 * (k : ℝ)) := by linarith
    have hhp10k_ge : 20 ≤ hp p (10 * k) := by
      have h := hp_ge_mul_pred p (10 * k)
      have h1 : 20 ≤ 10 * k := by omega
      have h2 : 1 ≤ p - 1 := by omega
      have h3 : 20 * 1 ≤ (10 * k) * (p - 1) := Nat.mul_le_mul h1 h2
      omega
    have hhp10k_real : (20 : ℝ) ≤ (hp p (10 * k) : ℝ) := by exact_mod_cast hhp10k_ge
    set B : ℝ := 60 * Real.logb 2 (2 * (k : ℝ)) * (hp p (10 * k) : ℝ)
    have hB_ge : (2400 : ℝ) ≤ B := by
      dsimp only [B]
      nlinarith
    set n : ℕ := Nat.floor B
    have hn_le_B : (n : ℝ) ≤ B := Nat.floor_le (by linarith)
    have hB_sub_lt_n : B - 1 < (n : ℝ) := Nat.sub_one_lt_floor B
    suffices hprop : HasZeroSumCycleProp (Fin k → ZMod p) n by
      have hfp_le_n : fp p k ≤ n := by
        rw [fp_def]
        exact zeroSumCycleNum_le hprop
      have hfp_real : (fp p k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hfp_le_n
      exact hfp_real.trans hn_le_B
    rw [hasZeroSumCycleProp_def]
    intro w
    by_contra hw
    set t : ℕ := Nat.ceil (10 * Real.logb 2 (k : ℝ))
    have ht_ge : 10 * Real.logb 2 (k : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
    have ht_lt : (t : ℝ) < 10 * Real.logb 2 (k : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
    obtain ⟨G, hG⟩ := exists_isUsefulReduced w t
    have hGvalid : GadgetSeqValid G := (isUseful_def w G ▸ (isUsefulReduced_def w G ▸ hG).1).1
    have hGred : ∀ j : Fin t, IsReduced (gadgetSeqVals w G j) := (isUsefulReduced_def w G ▸ hG).2
    set W : Finset (Fin n) := Finset.univ.biUnion (gadgetSeqVerts G)
    have hW_card : W.card ≤ 3 * t * hp p k := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin t)),
          (gadgetSeqVerts G j).card ≤ 3 * hp p k := by
        intro j _
        rw [gadgetSeqVerts_def]
        have h1 := card_biUnion_verts_le hGvalid (Finset.Subset.refl (G j))
        have h2 : (G j).card ≤ hp p k := by
          have hred := (hGred j).card_le_hp
          simpa [gadgetSeqVals_def] using hred
        omega
      calc W.card ≤ ∑ j : Fin t, (gadgetSeqVerts G j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin t, (3 * hp p k) := Finset.sum_le_sum hterm
        _ = t * (3 * hp p k) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
        _ = 3 * t * hp p k := by ring
    have hW_add3_lt : W.card + 3 < n := by
      have hhp_le : (hp p k : ℝ) ≤ (hp p (10 * k) : ℝ) := by
        exact_mod_cast hp_mono (p := p) (by omega : k ≤ 10 * k)
      have hW_real : (W.card : ℝ) ≤ 3 * (t : ℝ) * (hp p k : ℝ) := by exact_mod_cast hW_card
      have ht_le_10 : (t : ℝ) ≤ 10 * Real.logb 2 (2 * (k : ℝ)) := by linarith
      have h3t : 3 * (t : ℝ) * (hp p k : ℝ) ≤ B / 2 := by
        dsimp only [B]
        have h1 : 3 * (t : ℝ) * (hp p k : ℝ) ≤ 3 * (t : ℝ) * (hp p (10 * k) : ℝ) := by
          nlinarith
        have h2 : 3 * (t : ℝ) * (hp p (10 * k) : ℝ) ≤
            3 * (10 * Real.logb 2 (2 * (k : ℝ))) * (hp p (10 * k) : ℝ) := by
          nlinarith
        linarith
      have hlt_real : ((W.card + 3 : ℕ) : ℝ) < (n : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hlt_real
    have hW_lt_univ : W.card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨v₀, _, hv₀W⟩ := Finset.exists_mem_notMem_of_card_lt_card hW_lt_univ
    have hv₀ : ∀ j : Fin t, v₀ ∉ gadgetSeqVerts G j := fun j hj ↦
      hv₀W (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩)
    obtain ⟨w', hw'0, hw'cyc, hw'val⟩ := exists_weighting_zero_out_edges w hw v₀
    have hG' : IsUsefulReduced w' G := isUsefulReduced_of_val_eq hG hw'val
    have hG'useful : IsUseful w' G := (isUsefulReduced_def w' G ▸ hG').1
    have hcard_rem : ∀ i : Fin t, i.val + 1 < t →
        2 ≤ (Finset.univ \
          (insert v₀ ((Finset.univ.filter (· ≤ i)).biUnion (gadgetSeqVerts G)))).card := by
      intro i _
      have hsub : insert v₀ ((Finset.univ.filter (· ≤ i)).biUnion (gadgetSeqVerts G)) ⊆
          insert v₀ W := by
        refine Finset.insert_subset_insert v₀ ?_
        intro x hx
        obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxj⟩
      have h1 : (insert v₀ ((Finset.univ.filter (· ≤ i)).biUnion (gadgetSeqVerts G))).card ≤
          W.card + 1 :=
        (Finset.card_le_card hsub).trans (Finset.card_insert_le v₀ W)
      have h2 : (Finset.univ \
          (insert v₀ ((Finset.univ.filter (· ≤ i)).biUnion (gadgetSeqVerts G)))).card =
          n - (insert v₀ ((Finset.univ.filter (· ≤ i)).biUnion (gadgetSeqVerts G))).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨hdim_pos, hdim_lt, _⟩ :=
      useful_dim_strict_decreasing_of_card (by omega : 1 ≤ k) hw'cyc hG'useful hv₀ hw'0 hcard_rem
    obtain ⟨m, hm3, hmt, hslow⟩ := exists_slow_drop_index hk_ge2 ht_ge (gadgetSeqDim w' G) hdim_lt
    set i₀ : Fin t := ⟨m - 3, by omega⟩
    set i₂ : Fin t := ⟨m - 1, by omega⟩
    obtain ⟨Z, hZcard, hZedges⟩ :=
      exists_badSet_card_and_edges hG'useful hv₀ hw'0 hm3 hmt (hdim_lt i₂)
    set d₀ := gadgetSeqDim w' G i₀
    have hd₀_pos : 1 ≤ d₀ := hdim_pos i₀ (by simp [i₀]; omega)
    have hd₀_lt : d₀ < k := hdim_lt i₀
    have hR_lt : (Finset.univ \ Z).card < fp p d₀ := by
      have h := card_sdiff_lt_fp_of_edges_in_stab hw'cyc hZedges
      simpa [d₀, gadgetSeqDim_def] using h
    have hn_eq : Z.card + (Finset.univ \ Z).card = n := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Z)
      rw [Finset.card_univ, Fintype.card_fin] at h
      omega
    have hih : (fp p d₀ : ℝ) ≤ 60 * Real.logb 2 (2 * (d₀ : ℝ)) * (hp p (10 * d₀) : ℝ) :=
      ih d₀ hd₀_lt hd₀_pos
    have hlogd₀_le : Real.logb 2 (2 * (d₀ : ℝ)) ≤ Real.logb 2 (2 * (k : ℝ)) := by
      have hd₀_pos_r : (0 : ℝ) < 2 * (d₀ : ℝ) := by
        have : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀_pos
        linarith
      have hd₀_le_r : 2 * (d₀ : ℝ) ≤ 2 * (k : ℝ) := by
        have : (d₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt hd₀_lt
        linarith
      exact Real.logb_le_logb_of_le (by norm_num) hd₀_pos_r hd₀_le_r
    have hR_real : ((Finset.univ \ Z).card : ℝ) ≤
        60 * Real.logb 2 (2 * (k : ℝ)) * (hp p (10 * d₀) : ℝ) := by
      have h1 : ((Finset.univ \ Z).card : ℝ) ≤ (fp p d₀ : ℝ) := by
        exact_mod_cast le_of_lt hR_lt
      have h2 : (0 : ℝ) ≤ (hp p (10 * d₀) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hhp_slow : hp p (k - gadgetSeqDim w' G i₂) ≤ hp p (10 * (k - d₀)) := hp_mono hslow
    have hhp_diff_ge1 : (1 : ℝ) ≤ (hp p (10 * (k - d₀)) : ℝ) := by
      have h1 := hp_ge_mul_pred p (10 * (k - d₀))
      have h2 : 1 ≤ 10 * (k - d₀) := by omega
      have h3 : 1 ≤ p - 1 := by omega
      have h4 : 1 * 1 ≤ (10 * (k - d₀)) * (p - 1) := Nat.mul_le_mul h2 h3
      exact_mod_cast (by omega : 1 ≤ hp p (10 * (k - d₀)))
    have hZ_real : (Z.card : ℝ) ≤
        60 * Real.logb 2 (2 * (k : ℝ)) * (hp p (10 * (k - d₀)) : ℝ) - 54 := by
      have h1 : (Z.card : ℝ) ≤ 6 * (m : ℝ) * (hp p (10 * (k - d₀)) : ℝ) := by
        have hle : Z.card ≤ 6 * m * hp p (10 * (k - d₀)) :=
          hZcard.trans (Nat.mul_le_mul_left _ hhp_slow)
        exact_mod_cast hle
      have hm_le_t : (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast hmt
      have h6m : 6 * (m : ℝ) ≤ 60 * Real.logb 2 (2 * (k : ℝ)) - 54 := by linarith
      nlinarith
    have hadd : hp p (10 * (k - d₀)) + hp p (10 * d₀) ≤ hp p (10 * k) := by
      have h := hp_add_le p (10 * (k - d₀)) (10 * d₀)
      have heq : 10 * (k - d₀) + 10 * d₀ = 10 * k := by omega
      rwa [heq] at h
    have hadd_real :
        (hp p (10 * (k - d₀)) : ℝ) + (hp p (10 * d₀) : ℝ) ≤ (hp p (10 * k) : ℝ) := by
      exact_mod_cast hadd
    have hn_real : (n : ℝ) = (Z.card : ℝ) + ((Finset.univ \ Z).card : ℝ) := by
      exact_mod_cast hn_eq.symm
    have hn_le : (n : ℝ) ≤ B - 54 := by
      dsimp only [B]
      nlinarith
    linarith

/-- Theorem `thm:main`: for every prime $p$ and integer $k \ge 1$,
$f(\mathbb{Z}_p^k) \le 600 p \cdot k (\log_2(10k))^2$. -/
theorem fp_le_main {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    (fp p k : ℝ) ≤ 600 * (p : ℝ) * (k : ℝ) * (Real.logb 2 (10 * (k : ℝ))) ^ 2 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hstep := fp_le_step (p := p) hk
  have hhp := hp_le_upper (p := p) (k := 10 * k) (by omega)
  push_cast at hhp
  set a := Real.logb 2 (2 * (k : ℝ))
  set b := Real.logb 2 (10 * (k : ℝ))
  have ha_nonneg : (0 : ℝ) ≤ a := Real.logb_nonneg (by norm_num) (by linarith)
  have hb_nonneg : (0 : ℝ) ≤ b := Real.logb_nonneg (by norm_num) (by linarith)
  have ha_add1_le_b : a + 1 ≤ b := by
    dsimp only [a, b]
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      ← Real.logb_mul (by linarith) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hab_sq : a * (b + 1) ≤ b ^ 2 := by nlinarith
  have h1 : (fp p k : ℝ) ≤ 60 * a * ((p - 1 : ℝ) * (b + 1) * (10 * (k : ℝ))) :=
    hstep.trans (mul_le_mul_of_nonneg_left hhp (by linarith))
  have h2 : 60 * a * ((p - 1 : ℝ) * (b + 1) * (10 * (k : ℝ))) =
      600 * (p - 1 : ℝ) * (k : ℝ) * (a * (b + 1)) := by ring
  rw [h2] at h1
  have h3 : 600 * (p - 1 : ℝ) * (k : ℝ) * (a * (b + 1)) ≤
      600 * (p : ℝ) * (k : ℝ) * b ^ 2 := by
    have h4 : 600 * (p - 1 : ℝ) * (k : ℝ) * (a * (b + 1)) ≤
        600 * (p - 1 : ℝ) * (k : ℝ) * b ^ 2 := by
      nlinarith
    have h5 : 600 * (p - 1 : ℝ) * (k : ℝ) * b ^ 2 ≤
        600 * (p : ℝ) * (k : ℝ) * b ^ 2 := by
      have hb2 : (0 : ℝ) ≤ b ^ 2 := sq_nonneg b
      nlinarith
    exact h4.trans h5
  exact h1.trans h3

/-- Stronger version of Theorem `thm:pis2` holding for all $k \ge 1$:
$f(\mathbb{Z}_2^k) \le 600 k \log_2(2k)$. -/
theorem fp_two_le_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    (fp 2 k : ℝ) ≤ 600 * (k : ℝ) * Real.logb 2 (2 * (k : ℝ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := fp_le_step (p := 2) hk
  rw [hp_two (10 * k)] at h
  push_cast at h
  linarith

/-- Theorem `thm:pis2`: for every integer $k \ge 2$,
$f(\mathbb{Z}_2^k) \le 600 k \log_2(2k)$. -/
theorem fp_two_le {k : ℕ} (hk : 2 ≤ k) :
    (fp 2 k : ℝ) ≤ 600 * (k : ℝ) * Real.logb 2 (2 * (k : ℝ)) :=
  fp_two_le_of_one_le (by omega)

end MainTheorems

end

end Papers.arxiv_2306_09033
