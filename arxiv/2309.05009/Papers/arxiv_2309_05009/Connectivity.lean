module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "Dual of the Hopf Algebra
   Consisting of the Adjacency Matrices", arXiv:2309.05009 (v1),
   https://arxiv.org/abs/2309.05009. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05009/README.md.
-/

public import Papers.arxiv_2309_05009.Submatrix

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Connectivity, Component Partitions, Proposition 2.2, and Corollaries 2.1–2.3

Formalizes Definition 2.2 and Remark 2.2 (equivalence of direct-sum indecomposability and graph
connectivity under `NoIsolated`), zero-cross-edge rigidity of block-sum decompositions,
Proposition 2.2, Corollaries 2.1–2.3, and monoid generation of `AdjClass` and `ExtAdjClass` by
connected classes.

## Main declarations

- `Papers.arxiv_2309_05009.IsDef22Connected`, `isConn_adjMatrix_two_iff`,
  `isDef22Connected_iff_isConn`: Definition 2.2 and Remark 2.2.
- `Papers.arxiv_2309_05009.cor_2_3_refines_of_subset` and `finpartition_unique_of_isConn`:
  Corollary 2.3 and uniqueness of connected-block partitions.
- `Papers.arxiv_2309_05009.SymMat.compFinpartition`, `cor_2_1_disconnected_iff_finpartition`,
  `prop_2_2_disconnected_decomp`: Corollary 2.1 and Proposition 2.2.
- `Papers.arxiv_2309_05009.cor_2_2_closure_connClass` and `cor_2_2_ext_closure_isConn`:
  Corollary 2.2 (ordinary and extended).

## Source correspondence

Formalizes Section 2.1 (Definition 2.2, Remark 2.2, Proposition 2.2, Corollaries 2.1–2.3, and the
extended generalization on lines 539–635) of Zhou Mai, *Dual of the Hopf Algebra Consisting of the
Adjacency Matrices*, `arXiv:2309.05009v1`.
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators

/-! ### Definition 2.2 and Remark 2.2: direct-sum indecomposability vs. graph connectivity -/

/-- Definition 2.2 (`main.tex` lines 539–558, plus Remark 2.2 bullet 4 for `m = 0`):
direct-sum connectedness of `M ∈ M_adj(m, ℕ)`. -/
def IsDef22Connected {m : ℕ} (M : AdjMatrix m) : Prop :=
  if 4 ≤ m then
    ¬ ∃ (k : ℕ) (_ : 2 ≤ k) (_ : 2 ≤ m - k) (M₁ : AdjMatrix k) (M₂ : AdjMatrix (m - k)),
        M₁ ≠ 0 ∧ M₂ ≠ 0 ∧ Nonempty (MatrixIso M (M₁.directSum M₂))
  else if 2 ≤ m then
    M.NoIsolated
  else
    m = 0

/-- Walks in `M.sum N` cannot cross from `Sum.inl` to `Sum.inr`. -/
private lemma not_reachable_sum_inl_inr {V W : Type*} (M : SymMat V) (N : SymMat W)
    (v : V) (w : W) : ¬ (M.sum N).supportGraph.Reachable (Sum.inl v) (Sum.inr w) := by
  rintro ⟨p⟩
  have hstay : ∀ {x y : V ⊕ W}, (M.sum N).supportGraph.Walk x y →
      (∃ a, x = Sum.inl a) → ∃ b, y = Sum.inl b := by
    intro x y q
    induction q with
    | nil => exact id
    | @cons x z y hadj q ih =>
      rintro ⟨a, rfl⟩
      cases z with
      | inl a' => exact ih ⟨a', rfl⟩
      | inr b' => rw [SymMat.supportGraph_adj] at hadj; simp at hadj
  obtain ⟨b, hb⟩ := hstay p ⟨v, rfl⟩
  exact Sum.inl_ne_inr hb.symm

/-- Remark 2.2(2) (`main.tex` lines 574–578): for `M ∈ M_adj(2, ℕ)`, `M` is connected iff
`M ≠ 0`. -/
theorem isConn_adjMatrix_two_iff (M : AdjMatrix 2) : M.IsConn ↔ M ≠ 0 := by
  rw [SymMat.isConn_iff]
  constructor
  · rintro ⟨hnt, hconn⟩ h0
    have hno := SymMat.IsGraphConnected.noIsolated ((SymMat.isGraphConnected_iff M).mpr hconn) hnt
    obtain ⟨j, hj⟩ := (SymMat.noIsolated_iff M).mp hno 0
    rw [h0] at hj; simp at hj
  · intro hne
    have h01 : 0 < M.mat 0 1 := by
      by_contra hle
      have h0 : M.mat 0 1 = 0 := by omega
      apply hne
      ext i j
      fin_cases i <;> fin_cases j
      · exact M.diag_zero 0
      · exact h0
      · rw [M.mat_symm]; exact h0
      · exact M.diag_zero 1
    have hadj : M.supportGraph.Adj 0 1 := (SymMat.supportGraph_adj M 0 1).mpr h01
    refine ⟨inferInstance, ⟨fun i j ↦ ?_⟩⟩
    fin_cases i <;> fin_cases j
    · exact .rfl
    · exact hadj.reachable
    · exact hadj.reachable.symm
    · exact .rfl

theorem isDef22Connected_two_iff (M : AdjMatrix 2) : IsDef22Connected M ↔ M ≠ 0 := by
  unfold IsDef22Connected
  simp only [show ¬ (4 ≤ 2) by omega, ↓reduceIte, show 2 ≤ 2 by omega]
  constructor
  · intro hno h0
    obtain ⟨j, hj⟩ := (SymMat.noIsolated_iff M).mp hno 0
    rw [h0] at hj; simp at hj
  · intro hne
    exact ((isConn_adjMatrix_two_iff M).mpr hne).noIsolated

/-- Remark 2.2(1) (`main.tex` lines 570–572): under `NoIsolated` and `2 ≤ m`, Definition 2.2
connectedness is equivalent to graph connectivity `M.IsConn`. -/
theorem isDef22Connected_iff_isConn {m : ℕ} {M : AdjMatrix m}
    (hm : 2 ≤ m) (hM : M.NoIsolated) :
    IsDef22Connected M ↔ M.IsConn := by
  have hM' := (SymMat.noIsolated_iff M).mp hM
  unfold IsDef22Connected
  by_cases hm4 : 4 ≤ m
  · simp only [hm4, ↓reduceIte]
    have hnt : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
    constructor
    · intro hindecomp
      rw [SymMat.isConn_iff]
      refine ⟨hnt, ⟨fun u v ↦ ?_⟩⟩
      by_contra hnr
      classical
      let S : Finset (Fin m) := Finset.univ.filter fun x ↦ M.supportGraph.Reachable u x
      let T : Finset (Fin m) := Sᶜ
      have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, .rfl⟩
      have hvT : v ∈ T := by
        rw [Finset.mem_compl, Finset.mem_filter]
        exact fun ⟨_, h⟩ ↦ hnr h
      obtain ⟨u', hu'⟩ := hM' u
      have huu' : u ≠ u' := fun h ↦ by subst h; simp at hu'
      have hu'S : u' ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ u', ((SymMat.supportGraph_adj M u u').mpr hu').reachable⟩
      have hScard : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨u, huS, u', hu'S, huu'⟩
      obtain ⟨v', hv'⟩ := hM' v
      have hvv' : v ≠ v' := fun h ↦ by subst h; simp at hv'
      have hv'T : v' ∈ T := by
        rw [Finset.mem_compl, Finset.mem_filter]
        rintro ⟨_, hr⟩
        exact hnr (hr.trans ((SymMat.supportGraph_adj M v v').mpr hv').reachable.symm)
      have hTcard : 2 ≤ T.card := Finset.one_lt_card.mpr ⟨v, hvT, v', hv'T, hvv'⟩
      have hST : S.card + T.card = m := by simp [T]
      have hTk : T.card = m - S.card := by omega
      let M₁ : AdjMatrix S.card := SymMat.finSubmatHom S M
      let M₂ : AdjMatrix (m - S.card) :=
        (SymMat.finSubmatHom T M).reindex (Fin.castOrderIso hTk.symm).toEquiv
      have hcross : ∀ x ∈ S, ∀ y ∈ T, M.mat x y = 0 := by
        intro x hx y hy
        by_contra hpos
        have hadj : M.supportGraph.Adj x y :=
          (SymMat.supportGraph_adj M x y).mpr (Nat.pos_of_ne_zero hpos)
        have hyS : y ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ y, (Finset.mem_filter.mp hx).2.trans hadj.reachable⟩
        exact (Finset.mem_compl.mp hy) hyS
      have hM₁_ne : M₁ ≠ 0 := by
        intro h0
        have h1 : (M₁.reindex (S.orderIsoOfFin rfl).symm.toEquiv).mat ⟨u, huS⟩ ⟨u', hu'S⟩ = 0 := by
          rw [h0]; rfl
        have h2 : (M₁.reindex (S.orderIsoOfFin rfl).symm.toEquiv).mat ⟨u, huS⟩ ⟨u', hu'S⟩ =
            M.mat u u' := by simp [M₁]
        omega
      have hM₂_ne : M₂ ≠ 0 := by
        intro h0
        have h1 : ((M₂.reindex (Fin.castOrderIso hTk).toEquiv).reindex
            (T.orderIsoOfFin rfl).symm.toEquiv).mat ⟨v, hvT⟩ ⟨v', hv'T⟩ = 0 := by
          rw [h0]; rfl
        have h2 : ((M₂.reindex (Fin.castOrderIso hTk).toEquiv).reindex
            (T.orderIsoOfFin rfl).symm.toEquiv).mat ⟨v, hvT⟩ ⟨v', hv'T⟩ = M.mat v v' := by
          simp [M₂]
        omega
      apply hindecomp
      refine ⟨S.card, hScard, by omega, M₁, M₂, hM₁_ne, hM₂_ne, ?_⟩
      let eST : Fin m ≃ S ⊕ T :=
        { toFun := fun x ↦
            if hx : x ∈ S then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
          invFun := Sum.elim Subtype.val Subtype.val
          left_inv := fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]
          right_inv := fun z ↦ by
            cases z with
            | inl a => simp [a.2]
            | inr b => simp [Finset.mem_compl.mp b.2] }
      refine ⟨(MatrixIso.mk eST ?_).trans
        ((MatrixIso.sumCongr
          (MatrixIso.ofReindex (S.orderIsoOfFin rfl).toEquiv (M.submat S)).symm
          ((MatrixIso.ofReindex (T.orderIsoOfFin rfl).toEquiv (M.submat T)).symm.trans
            (MatrixIso.ofReindex (Fin.castOrderIso hTk.symm).toEquiv _).symm)).trans
          (MatrixIso.ofReindex finSumFinEquiv.symm (M₁.sum M₂)).symm)⟩
      intro i j
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · simp [eST, hi, hj]
      · simp [eST, hi, hj, hcross i hi j (Finset.mem_compl.mpr hj)]
      · rw [M.mat_symm, hcross j hj i (Finset.mem_compl.mpr hi)]; simp [eST, hi, hj]
      · simp [eST, hi, hj]
    · rintro hconn ⟨k, hk1, hk2, M₁, M₂, _, _, ⟨e⟩⟩
      have hdconn : (M₁.sum M₂).IsConn :=
        (SymMat.isConn_reindex finSumFinEquiv.symm (M₁.sum M₂)).mp (e.isConn_iff.mp hconn)
      have hr := ((SymMat.isConn_iff (M₁.sum M₂)).mp hdconn).2.preconnected
        (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨0, by omega⟩)
      exact not_reachable_sum_inl_inr M₁ M₂ ⟨0, by omega⟩ ⟨0, by omega⟩ hr
  · simp only [hm4, ↓reduceIte, hm]
    refine ⟨fun _ ↦ ?_, fun h ↦ h.noIsolated⟩
    have hm23 : m = 2 ∨ m = 3 := by omega
    rcases hm23 with rfl | rfl
    · refine (isConn_adjMatrix_two_iff M).mpr fun h0 ↦ ?_
      obtain ⟨j, hj⟩ := hM' 0
      rw [h0] at hj; simp at hj
    · rw [SymMat.isConn_iff]
      refine ⟨inferInstance, ⟨fun u v ↦ ?_⟩⟩
      by_cases huv : u = v
      · subst huv; exact .rfl
      · by_cases hadj : 0 < M.mat u v
        · exact ((SymMat.supportGraph_adj M u v).mpr hadj).reachable
        · obtain ⟨w₁, hw₁⟩ := hM' u
          obtain ⟨w₂, hw₂⟩ := hM' v
          have hw₁u : w₁ ≠ u := fun h ↦ by subst h; simp at hw₁
          have hw₁v : w₁ ≠ v := fun h ↦ by subst h; exact hadj hw₁
          have hw₂v : w₂ ≠ v := fun h ↦ by subst h; simp at hw₂
          have hw₂u : w₂ ≠ u := fun h ↦ by subst h; rw [M.mat_symm] at hw₂; exact hadj hw₂
          have hw : w₁ = w₂ := by
            fin_cases u <;> fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;>
              first | rfl | contradiction
          subst hw
          exact ((SymMat.supportGraph_adj M u w₁).mpr hw₁).reachable.trans
            ((SymMat.supportGraph_adj M v w₁).mpr hw₂).reachable.symm

/-! ### Component `Finpartition`, rigidity, Proposition 2.2, and Corollaries 2.1–2.3 -/

/-- Canonical equivalence `(Finset.univ : Finset V) ≃ V`. -/
@[expose] def finsetUnivEquiv (V : Type*) [Fintype V] : (Finset.univ : Finset V) ≃ V where
  toFun := Subtype.val
  invFun v := ⟨v, Finset.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Zero-cross-edge rigidity: if `M_s` is isomorphic to the block direct sum over
`P : Finpartition s`, then `M` has zero entries between distinct blocks of `P`. -/
lemma eq_zero_cross_of_iso_sigmaSum {V : Type*} [DecidableEq V] {M : SymMat V}
    {s : Finset V} {P : Finpartition s}
    (hiso : Nonempty (MatrixIso (M.submat s) (SymMat.sigmaSum fun B : P.parts ↦ M.submat B.1)))
    {B₁ B₂ : Finset V} (hB₁ : B₁ ∈ P.parts) (hB₂ : B₂ ∈ P.parts) (hne : B₁ ≠ B₂)
    {u v : V} (hu : u ∈ B₁) (hv : v ∈ B₂) :
    M.mat u v = 0 := by
  obtain ⟨e⟩ := hiso
  have hdeg : (M.submat s).degree =
      (SymMat.sigmaSum fun B : P.parts ↦ M.submat B.1).degree := e.degree_eq
  rw [SymMat.degree_sigmaSum] at hdeg
  have h2a : 2 * (M.submat s).degree = ∑ x : s, ∑ y : s, M.mat x.1 y.1 :=
    SymMat.two_mul_degree (M.submat s)
  have h2b : 2 * ∑ B : P.parts, (M.submat B.1).degree =
      ∑ B : P.parts, ∑ x : B.1, ∑ y : B.1, M.mat x.1 y.1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun B _ ↦ SymMat.two_mul_degree (M.submat B.1)
  rw [← hdeg, h2a] at h2b
  have hR : (∑ x : Σ B : P.parts, B.1, ∑ y : Σ B : P.parts, B.1,
      (if x.1 = y.1 then M.mat x.2.1 y.2.1 else 0)) =
      ∑ B : P.parts, ∑ x : B.1, ∑ y : B.1, M.mat x.1 y.1 := by
    simp only [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single B]
    · simp
    · intro B' _ hBB'; simp [hBB'.symm]
    · intro h; exact (h (Finset.mem_univ B)).elim
  have hReindex : (∑ x : s, ∑ y : s, M.mat x.1 y.1) =
      ∑ x : Σ B : P.parts, B.1, ∑ y : Σ B : P.parts, B.1, M.mat x.2.1 y.2.1 := by
    refine Fintype.sum_equiv P.equivSigmaParts _ _ fun x ↦ ?_
    exact Fintype.sum_equiv P.equivSigmaParts _ _ fun y ↦ rfl
  have hEqSum : (∑ x : Σ B : P.parts, B.1, ∑ y : Σ B : P.parts, B.1,
      (if x.1 = y.1 then M.mat x.2.1 y.2.1 else 0)) =
      ∑ x : Σ B : P.parts, B.1, ∑ y : Σ B : P.parts, B.1, M.mat x.2.1 y.2.1 := by
    rw [hR, ← h2b, hReindex]
  have hle : ∀ x y : Σ B : P.parts, B.1,
      (if x.1 = y.1 then M.mat x.2.1 y.2.1 else 0) ≤ M.mat x.2.1 y.2.1 := by
    intro x y; split_ifs <;> omega
  let x₀ : Σ B : P.parts, B.1 := ⟨⟨B₁, hB₁⟩, ⟨u, hu⟩⟩
  let y₀ : Σ B : P.parts, B.1 := ⟨⟨B₂, hB₂⟩, ⟨v, hv⟩⟩
  have hx₀y₀ : x₀.1 ≠ y₀.1 := fun h ↦ hne (congrArg Subtype.val h)
  by_contra huv
  have hpos : 0 < M.mat x₀.2.1 y₀.2.1 := Nat.pos_of_ne_zero huv
  have hlt_row : (∑ y : Σ B : P.parts, B.1, (if x₀.1 = y.1 then M.mat x₀.2.1 y.2.1 else 0)) <
      ∑ y : Σ B : P.parts, B.1, M.mat x₀.2.1 y.2.1 :=
    Finset.sum_lt_sum (fun y _ ↦ hle x₀ y) ⟨y₀, Finset.mem_univ y₀, by simp [hx₀y₀, hpos]⟩
  have hlt_all := Finset.sum_lt_sum (fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hle x y)
    ⟨x₀, Finset.mem_univ x₀, hlt_row⟩
  omega

/-- Corollary 2.3 (`main.tex` lines 614–630): if `J ⊆ I`, `M_I` decomposes over `P ∈ Part(I)` and
`M_J` decomposes over `Q ∈ Part(J)` into connected blocks, then every block of `Q` is contained in
some block of `P`. -/
theorem cor_2_3_refines_of_subset {V : Type*} [DecidableEq V] (M : SymMat V)
    {I J : Finset V} (hJI : J ⊆ I) (P : Finpartition I) (Q : Finpartition J)
    (hMI : Nonempty (MatrixIso (M.submat I) (SymMat.sigmaSum fun B : P.parts ↦ M.submat B.1)))
    (_hMJ : Nonempty (MatrixIso (M.submat J) (SymMat.sigmaSum fun C : Q.parts ↦ M.submat C.1)))
    (hQconn : ∀ C ∈ Q.parts, (M.submat C).IsConn) :
    ∀ C ∈ Q.parts, ∃ B ∈ P.parts, C ⊆ B := by
  intro C hC
  obtain ⟨u, huC⟩ := Q.nonempty_of_mem_parts hC
  obtain ⟨B, hBP, huB⟩ := P.exists_mem (hJI ((Q.le hC) huC))
  refine ⟨B, hBP, fun v hvC ↦ ?_⟩
  have hconnC := ((SymMat.isConn_iff (M.submat C)).mp (hQconn C hC)).2
  obtain ⟨w⟩ := hconnC.preconnected ⟨u, huC⟩ ⟨v, hvC⟩
  have hwalk : ∀ {x y : C}, (M.submat C).supportGraph.Walk x y → x.1 ∈ B → y.1 ∈ B := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons x z y hadj p ih =>
      intro hxB
      obtain ⟨B', hB'P, hzB'⟩ := P.exists_mem (hJI ((Q.le hC) z.2))
      by_cases hBB' : B = B'
      · subst hBB'; exact ih hzB'
      · exfalso
        have h0 := eq_zero_cross_of_iso_sigmaSum hMI hBP hB'P hBB' hxB hzB'
        rw [SymMat.supportGraph_adj] at hadj
        change 0 < M.mat x.1 z.1 at hadj
        omega
  exact hwalk w huB

/-- Uniqueness of connected-block partitions: any two `Finpartition`s of `I` decomposing `M_I` into
connected blocks are equal. -/
theorem finpartition_unique_of_isConn {V : Type*} [DecidableEq V] (M : SymMat V) {I : Finset V}
    {P Q : Finpartition I}
    (hPIso : Nonempty (MatrixIso (M.submat I) (SymMat.sigmaSum fun B : P.parts ↦ M.submat B.1)))
    (hPConn : ∀ B ∈ P.parts, (M.submat B).IsConn)
    (hQIso : Nonempty (MatrixIso (M.submat I) (SymMat.sigmaSum fun C : Q.parts ↦ M.submat C.1)))
    (hQConn : ∀ C ∈ Q.parts, (M.submat C).IsConn) :
    P = Q := by
  ext B
  constructor
  · intro hBP
    obtain ⟨C, hCQ, hBC⟩ :=
      cor_2_3_refines_of_subset M (Finset.Subset.refl I) Q P hQIso hPIso hPConn B hBP
    obtain ⟨B', hB'P, hCB'⟩ :=
      cor_2_3_refines_of_subset M (Finset.Subset.refl I) P Q hPIso hQIso hQConn C hCQ
    obtain ⟨x, hxB⟩ := P.nonempty_of_mem_parts hBP
    have hBB' : B = B' := P.eq_of_mem_parts hBP hB'P hxB (hCB' (hBC hxB))
    subst hBB'
    exact le_antisymm hBC hCB' ▸ hCQ
  · intro hBQ
    obtain ⟨C, hCP, hBC⟩ :=
      cor_2_3_refines_of_subset M (Finset.Subset.refl I) P Q hPIso hQIso hQConn B hBQ
    obtain ⟨B', hB'Q, hCB'⟩ :=
      cor_2_3_refines_of_subset M (Finset.Subset.refl I) Q P hQIso hPIso hPConn C hCP
    obtain ⟨x, hxB⟩ := Q.nonempty_of_mem_parts hBQ
    have hBB' : B = B' := Q.eq_of_mem_parts hBQ hB'Q hxB (hCB' (hBC hxB))
    subst hBB'
    exact le_antisymm hBC hCB' ▸ hCP

/-- Canonical `Finpartition` of `Finset.univ` into the connected components of `M.supportGraph`. -/
noncomputable def SymMat.compFinpartition {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) : Finpartition (Finset.univ : Finset V) :=
  @Finpartition.ofSetoid V _ _ M.supportGraph.reachableSetoid (Classical.decRel _)

lemma SymMat.mem_part_compFinpartition_iff {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) {u v : V} :
    v ∈ M.compFinpartition.part u ↔ M.supportGraph.Reachable u v := by
  classical
  let _ : DecidableRel M.supportGraph.reachableSetoid.r := Classical.decRel _
  change v ∈ (@Finpartition.ofSetoid V _ _ M.supportGraph.reachableSetoid
    (Classical.decRel _)).part u ↔ M.supportGraph.Reachable u v
  exact Finpartition.mem_part_ofSetoid_iff_rel

lemma SymMat.compFinpartition_parts_isConn {V : Type*} [Fintype V] [DecidableEq V]
    {M : SymMat V} (hM : M.NoIsolated) {B : Finset V}
    (hB : B ∈ M.compFinpartition.parts) :
    (M.submat B).IsConn := by
  obtain ⟨v₀, hv₀B⟩ := M.compFinpartition.nonempty_of_mem_parts hB
  have hBeq : B = M.compFinpartition.part v₀ :=
    (M.compFinpartition.part_eq_of_mem hB hv₀B).symm
  have hmem : ∀ x : V, x ∈ B ↔ M.supportGraph.Reachable v₀ x := by
    intro x
    rw [hBeq]
    exact M.mem_part_compFinpartition_iff
  obtain ⟨w₀, hw₀⟩ := (SymMat.noIsolated_iff M).mp hM v₀
  have hvw : v₀ ≠ w₀ := fun h ↦ by subst h; simp at hw₀
  have hw₀B : w₀ ∈ B :=
    (hmem w₀).mpr ((SymMat.supportGraph_adj M v₀ w₀).mpr hw₀).reachable
  rw [SymMat.isConn_iff]
  have hnt : Nontrivial B := ⟨⟨⟨v₀, hv₀B⟩, ⟨w₀, hw₀B⟩, fun h ↦ hvw (congrArg Subtype.val h)⟩⟩
  have : Nonempty B := hnt.to_nonempty
  refine ⟨hnt, ⟨fun x y ↦ ?_⟩⟩
  have hxy : M.supportGraph.Reachable x.1 y.1 :=
    ((hmem x.1).mp x.2).symm.trans ((hmem y.1).mp y.2)
  obtain ⟨p⟩ := hxy
  have hwalk : ∀ {a b : V}, M.supportGraph.Walk a b →
      ∀ (ha : a ∈ B) (hb : b ∈ B), (M.submat B).supportGraph.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b q
    induction q with
    | nil => intro _ _; exact .rfl
    | @cons a c b hadj q ih =>
      intro ha hb
      have hc : c ∈ B := (hmem c).mpr (((hmem a).mp ha).trans hadj.reachable)
      have hadjB : (M.submat B).supportGraph.Adj ⟨a, ha⟩ ⟨c, hc⟩ :=
        (SymMat.supportGraph_adj (M.submat B) ⟨a, ha⟩ ⟨c, hc⟩).mpr
          ((SymMat.supportGraph_adj M a c).mp hadj)
      exact hadjB.reachable.trans (ih hc hb)
  exact hwalk p x.2 y.2

/-- Canonical isomorphism `M ≃ ⨁_{B ∈ compFinpartition} M_B`. -/
noncomputable def SymMat.compFinpartitionIso {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) :
    MatrixIso M (SymMat.sigmaSum fun B : M.compFinpartition.parts ↦ M.submat B.1) := by
  let P := M.compFinpartition
  let e := (finsetUnivEquiv V).symm.trans P.equivSigmaParts
  refine { toEquiv := e, map_mat := fun u v ↦ ?_ }
  change M.mat u v = (SymMat.sigmaSum fun B : P.parts ↦ M.submat B.1).mat (e u) (e v)
  by_cases h : (e u).1 = (e v).1
  · rw [SymMat.sigmaSum_mat_eq_of_fst_eq _ h]
    have hcast : ∀ {b₁ b₂ : P.parts} (hb : b₁ = b₂) (y : b₂.1), (hb ▸ y : b₁.1).1 = y.1 := by
      intro b₁ b₂ hb y; subst hb; rfl
    exact congrArg (M.mat u) (hcast h (e v).2).symm
  · rw [SymMat.sigmaSum_mat_ne _ h]
    by_contra hne
    have hadj : M.supportGraph.Adj u v :=
      (SymMat.supportGraph_adj M u v).mpr (Nat.pos_of_ne_zero hne)
    have hpart : P.part u = P.part v :=
      (P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ u))
        (M.mem_part_compFinpartition_iff.mpr hadj.reachable)).symm
    exact h (Subtype.ext hpart)

/-- Corollary 2.1 (`main.tex` lines 600–607): a non-isolated `M ∈ M_adj(m, ℕ)` (`m ≥ 2`) is
disconnected iff there exists `P ∈ Part([m])` with `|P| ≥ 2` such that each `M_B` is connected and
`M ≃ ⨁_{B ∈ P} M_B`. -/
theorem cor_2_1_disconnected_iff_finpartition {m : ℕ} {M : AdjMatrix m}
    (hm : 2 ≤ m) (hM : M.NoIsolated) :
    ¬ M.IsConn ↔
      ∃ P : Finpartition (Finset.univ : Finset (Fin m)),
        2 ≤ P.parts.card ∧
        (∀ B ∈ P.parts, (M.submat B).IsConn) ∧
        Nonempty (MatrixIso M (SymMat.sigmaSum fun B : P.parts ↦ M.submat B.1)) := by
  constructor
  · intro hdisc
    refine ⟨M.compFinpartition, ?_, fun B hB ↦ M.compFinpartition_parts_isConn hM hB,
      ⟨M.compFinpartitionIso⟩⟩
    have hne : M.compFinpartition.parts.Nonempty := M.compFinpartition.parts_nonempty
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))).ne_empty
    by_contra hlt
    have hcard1 : M.compFinpartition.parts.card = 1 := by have := hne.card_pos; omega
    obtain ⟨B, hBeq⟩ := Finset.card_eq_one.mp hcard1
    have hBM : B ∈ M.compFinpartition.parts := hBeq ▸ Finset.mem_singleton_self B
    have hB_univ : B = Finset.univ := by
      rw [← M.compFinpartition.biUnion_parts, hBeq, Finset.singleton_biUnion, id_eq]
    let eUniv : B ≃ Fin m :=
      { toFun := Subtype.val
        invFun := fun i ↦ ⟨i, hB_univ ▸ Finset.mem_univ i⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact hdisc (({ toEquiv := eUniv, map_mat := fun _ _ ↦ rfl } :
      MatrixIso (M.submat B) M).isConn_iff.mp (M.compFinpartition_parts_isConn hM hBM))
  · rintro ⟨P, hcard, _, ⟨e⟩⟩ hconn
    obtain ⟨B₁, hB₁, B₂, hB₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < P.parts.card)
    obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hB₁
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hB₂
    have hisoSub : Nonempty (MatrixIso (M.submat Finset.univ)
        (SymMat.sigmaSum fun B : P.parts ↦ M.submat B.1)) :=
      ⟨({ toEquiv := finsetUnivEquiv (Fin m), map_mat := fun _ _ ↦ rfl } :
          MatrixIso (M.submat Finset.univ) M).trans e⟩
    have hwalk : ∀ {x y : Fin m}, M.supportGraph.Walk x y → x ∈ B₁ → y ∈ B₁ := by
      intro x y p
      induction p with
      | nil => exact id
      | @cons x z y hadj p ih =>
        intro hx
        obtain ⟨B', hB', hz⟩ := P.exists_mem (Finset.mem_univ z)
        by_cases hBB' : B₁ = B'
        · subst hBB'; exact ih hz
        · exfalso
          have h0 := eq_zero_cross_of_iso_sigmaSum hisoSub hB₁ hB' hBB' hx hz
          rw [SymMat.supportGraph_adj] at hadj
          omega
    obtain ⟨w⟩ := ((SymMat.isConn_iff M).mp hconn).2.preconnected u v
    exact hne (P.eq_of_mem_parts hB₁ hB₂ (hwalk w hu) hv)

/-- Proposition 2.2 (`main.tex` lines 587–598): every disconnected non-isolated `M ∈ M_adj(m, ℕ)`
(`m ≥ 2`) decomposes in `AdjClass` as `{M} = {M_1} ⊕ ⋯ ⊕ {M_k}` (`k ≥ 2`) with each `M_i`
connected and `∑ m_i = m`. -/
theorem prop_2_2_disconnected_decomp {m : ℕ} {M : AdjMatrix m}
    (hm : 2 ≤ m) (hM : M.NoIsolated) (hdisc : ¬ M.IsConn) :
    ∃ (k : ℕ) (_ : 2 ≤ k) (sz : Fin k → ℕ) (comp : ∀ i : Fin k, AdjMatrix (sz i))
      (hconn : ∀ i : Fin k, (comp i).IsConn),
      (∑ i : Fin k, sz i) = m ∧
      AdjClass.ofSymMat M hM =
        ∏ i : Fin k, AdjClass.ofSymMat (comp i) (hconn i).noIsolated := by
  classical
  obtain ⟨P, hcard, hPconn, ⟨e⟩⟩ := (cor_2_1_disconnected_iff_finpartition hm hM).mp hdisc
  let eqv : Fin P.parts.card ≃ P.parts :=
    ((Fintype.equivFin P.parts).trans (Equiv.cast (congrArg Fin (Fintype.card_coe P.parts)))).symm
  let sz : Fin P.parts.card → ℕ := fun i ↦ (eqv i).1.card
  let comp : ∀ i : Fin P.parts.card, AdjMatrix (sz i) := fun i ↦ SymMat.finSubmatHom (eqv i).1 M
  have hconn : ∀ i, (comp i).IsConn := fun i ↦
    (SymMat.isConn_reindex _ _).mpr (hPconn (eqv i).1 (eqv i).2)
  refine ⟨P.parts.card, hcard, sz, comp, hconn, ?_, ?_⟩
  · calc (∑ i : Fin P.parts.card, (eqv i).1.card)
      _ = ∑ B : P.parts, B.1.card := Fintype.sum_equiv eqv _ _ fun _ ↦ rfl
      _ = ∑ B ∈ P.parts, B.card := Finset.sum_coe_sort P.parts Finset.card
      _ = (Finset.univ : Finset (Fin m)).card := P.sum_card_parts
      _ = m := Fintype.card_fin m
  · have hNoIso : ∀ B : P.parts, (M.submat B.1).NoIsolated := fun B ↦ (hPconn B.1 B.2).noIsolated
    have hM_eq : AdjClass.ofSymMat M hM =
        AdjClass.ofSymMat (SymMat.sigmaSum fun B : P.parts ↦ M.submat B.1)
          ((SymMat.noIsolated_sigmaSum_iff _).mpr hNoIso) :=
      AdjClass.ofSymMat_eq_iff.mpr ⟨e⟩
    rw [hM_eq, AdjClass.ofSymMat_sigmaSum _ hNoIso]
    symm
    refine Fintype.prod_equiv eqv _ _ fun i ↦ ?_
    exact AdjClass.ofSymMat_eq_iff.mpr ⟨MatrixIso.ofReindex _ _⟩

/-- Corollary 2.2 (`main.tex` lines 609–612): `M_adj(+∞, ℕ)` (`AdjClass`) is generated as a
commutative monoid by all connected classes. -/
theorem cor_2_2_closure_connClass :
    Submonoid.closure {x : AdjClass | x.IsConn} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨_, M, hM, rfl⟩ := AdjClass.exists_rep x
  have hNoIso : ∀ B : M.compFinpartition.parts, (M.submat B.1).NoIsolated := fun B ↦
    (M.compFinpartition_parts_isConn hM B.2).noIsolated
  have hiso : AdjClass.ofSymMat M hM =
      ∏ B : M.compFinpartition.parts, AdjClass.ofSymMat (M.submat B.1) (hNoIso B) := by
    rw [← AdjClass.ofSymMat_sigmaSum _ hNoIso]
    exact AdjClass.ofSymMat_eq_iff.mpr ⟨M.compFinpartitionIso⟩
  rw [hiso]
  refine prod_mem fun B _ ↦ Submonoid.subset_closure ?_
  exact (AdjClass.isConn_ofSymMat _ _).mpr (M.compFinpartition_parts_isConn hM B.2)

/-! ### Extended connected-component decomposition (`main.tex` lines 632–635) -/

/-- Canonical isomorphism `(M, b) ≃ ⨁_{B ∈ compFinpartition} (M_B, b_B)`. -/
noncomputable def ExtSymMat.compFinpartitionIso {V : Type*} [Fintype V] [DecidableEq V]
    (E : ExtSymMat V) :
    ExtMatrixIso E (ExtSymMat.sigmaSum fun B : E.mat.compFinpartition.parts ↦ E.submat B.1) where
  toMatrixIso := E.mat.compFinpartitionIso
  map_extVec _ := rfl

/-- Extended analogue of Corollary 2.2 (`main.tex` lines 632–635): `ExtAdjClass` is generated as a
commutative monoid by connected extended classes. -/
theorem cor_2_2_ext_closure_isConn :
    Submonoid.closure {x : ExtAdjClass | x.IsConn} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨_, E, hE, rfl⟩ := ExtAdjClass.exists_rep x
  have hNoIso : ∀ B : E.mat.compFinpartition.parts, (E.submat B.1).mat.NoIsolated := fun B ↦
    (E.mat.compFinpartition_parts_isConn hE B.2).noIsolated
  have hiso : ExtAdjClass.ofExtSymMat E hE =
      ∏ B : E.mat.compFinpartition.parts,
        ExtAdjClass.ofExtSymMat (E.submat B.1) (hNoIso B) := by
    rw [← ExtAdjClass.ofExtSymMat_sigmaSum _ hNoIso]
    exact ExtAdjClass.ofExtSymMat_eq_iff.mpr ⟨E.compFinpartitionIso⟩
  rw [hiso]
  refine prod_mem fun B _ ↦ Submonoid.subset_closure ?_
  exact (ExtAdjClass.isConn_ofExtSymMat _ _).mpr
    ((ExtSymMat.isConn_iff _).mpr (E.mat.compFinpartition_parts_isConn hE B.2))

end Papers.arxiv_2309_05009
