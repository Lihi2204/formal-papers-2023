module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amor Fahem, Aref Jeribi, Najib Kaddachi,
   "On existence theorems of a functional differential equations in partially ordered Banach
   algebras", arXiv:2301.03336v1, https://arxiv.org/abs/2301.03336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2301_03336.HybridFixedPoints

/-!
# Fixed-Point Theorems for $2 \times 2$ Block Operator Matrices

This module proves all fixed-point results of Section 4 of Fahem, Jeribi, and Kaddachi
(`arXiv:2301.03336v1`) for the $2 \times 2$ block operator matrix
$$\begin{pmatrix} A & B \cdot B' \\ C & D \end{pmatrix},$$
corresponding to the coupled system $x = A x + B y \cdot B' y$, $y = C x + D y$:

- **Theorem 4.1**: Existence of a fixed point $(x^*, y^*) \in E \times E$ via
  Theorem 2.3 when $(I - D)^{-1}$ exists and is partially nonlinear
  $\mathcal{D}$-Lipschitzian, $B'$ is partially continuous, and $C$ is partially compact
  (`exists_fixedPoint_blockMatrix_of_compact`).
- **Remark 4.1**: Global invertibility and $(1 - k)^{-1}$-Lipschitz bound for
  $(I - D)^{-1}$ when $D$ is a $k$-contraction (`existsUnique_oneSubInv_of_contractingWith`,
  `oneSubInvOfContracting`, `isPartiallyDLipschitz_oneSubInv_comp`).
- **Corollary 4.1**: Specialization of Theorem 4.1 when $D$ is a $k$-contraction
  (`exists_fixedPoint_blockMatrix_of_contraction`).
- **Corollary 4.2**: Dhage's fixed-point theorem for $x = A x + B x \cdot B' x$
  (`exists_fixedPoint_add_mul_of_partiallyCompact`).
- **Theorem 4.2**: Existence of a fixed point $(x^*, y^*) \in S \times S$ via
  Theorem 3.2 using the quotient inverse $\left(\frac{I - A}{T}\right)^{-1}$
  (`exists_fixedPoint_blockMatrix_of_inverse`).
- **Corollary 4.3**: Specialization of Theorem 4.2 when $D$ is a $k$-contraction
  with $C(S) \subseteq (I - D)(S)$ (`exists_fixedPoint_blockMatrix_of_inverse_contraction`).
- **Corollary 4.4**: Variant of Corollary 4.3 with $C(S) \subseteq (I - D)(E)$ and $B'$ partially
  completely continuous, yielding a fixed point $(x^*, y^*) \in S \times E$
  (`exists_fixedPoint_blockMatrix_of_inverse_contraction_prod`).

## Main declarations

- `Papers.arxiv_2301_03336.IsBlockMatrixFixedPt`: fixed point of the $2 \times 2$ block operator
  matrix.
- `Papers.arxiv_2301_03336.exists_fixedPoint_blockMatrix_of_compact`: Theorem 4.1.
- `Papers.arxiv_2301_03336.existsUnique_oneSubInv_of_contractingWith`,
  `Papers.arxiv_2301_03336.oneSubInvOfContracting`,
  `Papers.arxiv_2301_03336.isPartiallyDLipschitz_oneSubInv_comp`: Remark 4.1.
- `Papers.arxiv_2301_03336.exists_fixedPoint_blockMatrix_of_contraction`: Corollary 4.1.
- `Papers.arxiv_2301_03336.exists_fixedPoint_add_mul_of_partiallyCompact`: Corollary 4.2.
- `Papers.arxiv_2301_03336.exists_fixedPoint_blockMatrix_of_inverse`: Theorem 4.2.
- `Papers.arxiv_2301_03336.exists_fixedPoint_blockMatrix_of_inverse_contraction`: Corollary 4.3.
- `Papers.arxiv_2301_03336.exists_fixedPoint_blockMatrix_of_inverse_contraction_prod`: Corollary
  4.4.

## Source correspondence

Corresponds to Section 4 of `main.tex` (`arXiv:2301.03336v1`):

- Theorem 4.1: `exists_fixedPoint_blockMatrix_of_compact`.
- Remark 4.1: `existsUnique_oneSubInv_of_contractingWith`,
  `oneSubInvOfContracting`, `isPartiallyDLipschitz_oneSubInv_comp`.
- Corollary 4.1 & Corollary 4.2 (`\cite{dhage1}`): `exists_fixedPoint_blockMatrix_of_contraction`,
  `exists_fixedPoint_add_mul_of_partiallyCompact`.
- Theorem 4.2, Corollary 4.3, & Corollary 4.4:
  `exists_fixedPoint_blockMatrix_of_inverse`,
  `exists_fixedPoint_blockMatrix_of_inverse_contraction`,
  `exists_fixedPoint_blockMatrix_of_inverse_contraction_prod`.

## Formalization notes

In Section 4 of `arXiv:2301.03336v1` (Theorem 4.1, Corollaries 4.1–4.4, Theorem 4.2), the displayed
contraction conditions write $M \psi(r) \le r$ with $\psi(r) = (\psi_B \circ \psi_\phi \circ
\psi_C)(r) + \psi_A(r)$ (or $\psi_B + \psi_A(r)$), whereas the proofs use the strict bound
$M (\psi_B \circ \psi_\phi \circ \psi_C)(r) + \psi_A(r) < r$ for $r > 0$ (and
$M \psi_B(r) + \psi_A(r) < r$ in Corollary 4.2). Each theorem here uses the exact strict
inequality proved in the paper; see `Papers/arxiv_2301_03336/README.md` and
`Papers/arxiv_2301_03336/ErrataCounterexamples.lean` for compiling counterexamples to the literal
non-strict inequality.
-/

public section

namespace Papers.arxiv_2301_03336

open Set Filter Metric Bornology Topology Dynamics NNReal
open scoped Pointwise

section BlockMatrixDefs

/-- A pair `(x, y) : E × E` is a fixed point of the $2 \times 2$ block operator matrix
$\begin{pmatrix} A & B \cdot B' \\ C & D \end{pmatrix}$ if `x = A x + B y * B' y` and
`y = C x + D y`. -/
@[expose]
def IsBlockMatrixFixedPt {E : Type*} [Add E] [Mul E] (A B B' C D : E → E) (p : E × E) : Prop :=
  p.1 = A p.1 + B p.2 * B' p.2 ∧ p.2 = C p.1 + D p.2

/-- Characterization of `IsBlockMatrixFixedPt`. -/
@[simp, grind =]
theorem isBlockMatrixFixedPt_iff {E : Type*} [Add E] [Mul E] {A B B' C D : E → E} {p : E × E} :
    IsBlockMatrixFixedPt A B B' C D p ↔
      p.1 = A p.1 + B p.2 * B' p.2 ∧ p.2 = C p.1 + D p.2 := Iff.rfl

end BlockMatrixDefs

section KuratowskiChainHelpers

variable {E : Type*} [NormedAddCommGroup E] [PartialOrder E]

/-- Image measure bound for a partially nonlinear $\mathcal{D}$-Lipschitzian map on a bounded
chain: `α(G '' C) ≤ ψ (α(C))`. -/
theorem kuratowskiMeasure_image_le_of_isPartiallyDLipschitzOn {ψ : ℝ → ℝ} {G : E → E} {S C : Set E}
    (hG : IsPartiallyDLipschitzOn ψ G S) (hCS : C ⊆ S) (hC : IsChain (· ≤ ·) C)
    (hCbdd : IsBounded C) :
    kuratowskiMeasure (G '' C) ≤ ψ (kuratowskiMeasure C) := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp [kuratowskiMeasure_empty, hG.1.map_zero]
  · have hαC : 0 ≤ kuratowskiMeasure C := kuratowskiMeasure_nonneg hCbdd
    have hGC_bdd : IsBounded (G '' C) := by
      obtain ⟨M, hM⟩ := hCbdd.subset_closedBall 0
      refine Metric.isBounded_iff_subset_closedBall (G hCne.some) |>.2 ⟨ψ (2 * M), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_closedBall, dist_eq_norm]
      have hx_le : ‖x‖ ≤ M := by simpa using hM hx
      have hs_le : ‖hCne.some‖ ≤ M := by simpa using hM hCne.some_mem
      have hdiff_le : ‖x - hCne.some‖ ≤ 2 * M := by
        calc
          ‖x - hCne.some‖ ≤ ‖x‖ + ‖hCne.some‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add hx_le hs_le
          _ = 2 * M := (two_mul M).symm
      have hM0 : 0 ≤ M := (norm_nonneg x).trans hx_le
      exact (hG.2 x (hCS hx) hCne.some (hCS hCne.some_mem)
        (isChain_areComparable hC hx hCne.some_mem)).trans
        (hG.1.monotoneOn (norm_nonneg _) (mul_nonneg zero_le_two hM0) hdiff_le)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let y := ψ (kuratowskiMeasure C) + δ
    have hy : ψ (kuratowskiMeasure C) < y := by dsimp [y]; linarith
    have hright := hG.1.tendsto_nhdsWithin_Ici hαC
    have hev : ∀ᶠ r in nhdsWithin (kuratowskiMeasure C) (Ici (kuratowskiMeasure C)), ψ r < y :=
      (tendsto_order.1 hright).2 y hy
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    obtain ⟨r, hrcov, hr_lt⟩ := exists_isFiniteDiamCover_lt hCbdd hε
    rcases hrcov with ⟨hr0, t, ht_sub, ht_diam⟩
    have hr_ge : kuratowskiMeasure C ≤ r := kuratowskiMeasure_le_of_isFiniteDiamCover
      ⟨hr0, t, ht_sub, ht_diam⟩
    have hψr_lt : ψ r < y := by
      apply hball
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr_ge)]; linarith
      · exact mem_Ici.2 hr_ge
    classical
    let tG : Finset (Set E) := t.image fun u ↦ G '' (u ∩ C)
    have hcovG : IsFiniteDiamCover (G '' C) (ψ r) := by
      refine ⟨hG.1.nonneg hr0, tG, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 (ht_sub hx)
        exact mem_iUnion₂.2 ⟨G '' (u ∩ C), Finset.mem_image_of_mem _ hu,
          ⟨x, ⟨hxu, hx⟩, rfl⟩⟩
      · intro w hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
        refine ⟨hGC_bdd.subset (image_mono inter_subset_right), ?_⟩
        refine Metric.diam_le_of_forall_dist_le (hG.1.nonneg hr0) ?_
        rintro _ ⟨x₁, ⟨hx₁u, hx₁C⟩, rfl⟩ _ ⟨x₂, ⟨hx₂u, hx₂C⟩, rfl⟩
        rw [dist_eq_norm]
        have hd : ‖x₁ - x₂‖ ≤ r := by
          rw [← dist_eq_norm]
          exact (Metric.dist_le_diam_of_mem (ht_diam u hu).1 hx₁u hx₂u).trans
            (ht_diam u hu).2
        exact (hG.2 x₁ (hCS hx₁C) x₂ (hCS hx₂C) (isChain_areComparable hC hx₁C hx₂C)).trans
          (hG.1.monotoneOn (norm_nonneg _) hr0 hd)
    exact (kuratowskiMeasure_le_of_isFiniteDiamCover hcovG).trans hψr_lt.le

/-- In an order-closed topology, the closure of a chain is a chain. -/
theorem isChain_closure_of_orderClosed [OrderClosedTopology E] {C : Set E}
    (hC : IsChain (· ≤ ·) C) : IsChain (· ≤ ·) (closure C) := by
  intro x hx y hy hxy
  by_contra! hnot
  have hopen_xy : IsOpen {p : E × E | ¬p.1 ≤ p.2 ∧ ¬p.2 ≤ p.1} :=
    (isClosed_le continuous_fst continuous_snd).isOpen_compl.inter
      (isClosed_le continuous_snd continuous_fst).isOpen_compl
  have hnhds : {p : E × E | ¬p.1 ≤ p.2 ∧ ¬p.2 ≤ p.1} ∈ nhds (x, y) :=
    hopen_xy.mem_nhds hnot
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨U, hU, V, hV, hUV⟩ := hnhds
  obtain ⟨a, haU, haC⟩ := mem_closure_iff_nhds.1 hx U hU
  obtain ⟨b, hbV, hbC⟩ := mem_closure_iff_nhds.1 hy V hV
  have hab_in : (a, b) ∈ {p : E × E | ¬p.1 ≤ p.2 ∧ ¬p.2 ≤ p.1} := hUV ⟨haU, hbV⟩
  have hcomp : a ≤ b ∨ b ≤ a := by
    rcases eq_or_ne a b with rfl | hne
    · exact Or.inl le_rfl
    · exact hC haC hbC hne
  rcases hcomp with hle | hge
  · exact hab_in.1 hle
  · exact hab_in.2 hge

/-- Pointwise product of two bounded subsets of a normed ring is bounded. -/
private theorem isBounded_mul_of_isBounded {R : Type*} [NormedRing R] {U V : Set R}
    (hU : IsBounded U) (hV : IsBounded V) : IsBounded (U * V) := by
  obtain ⟨MU, hMU⟩ := hU.subset_closedBall 0
  obtain ⟨MV, hMV⟩ := hV.subset_closedBall 0
  rw [Metric.isBounded_iff_subset_closedBall (0 : R)]
  refine ⟨max MU 0 * MV, ?_⟩
  rintro _ ⟨u, hu, v, hv, rfl⟩
  rw [mem_closedBall, dist_zero_right]
  have hu_le : ‖u‖ ≤ max MU 0 := by
    have h0 := hMU hu
    rw [mem_closedBall, dist_zero_right] at h0
    exact le_max_of_le_left h0
  have hv_le : ‖v‖ ≤ MV := by simpa only [mem_closedBall, dist_zero_right] using hMV hv
  exact (norm_mul_le u v).trans (mul_le_mul hu_le hv_le (norm_nonneg v) (le_max_right MU 0))

/-- Pointwise sum of two bounded subsets of a normed group is bounded. -/
private theorem isBounded_add_of_isBounded {G : Type*} [NormedAddCommGroup G] {U V : Set G}
    (hU : IsBounded U) (hV : IsBounded V) : IsBounded (U + V) := by
  obtain ⟨MU, hMU⟩ := hU.subset_closedBall 0
  obtain ⟨MV, hMV⟩ := hV.subset_closedBall 0
  rw [Metric.isBounded_iff_subset_closedBall (0 : G)]
  refine ⟨MU + MV, ?_⟩
  rintro _ ⟨u, hu, v, hv, rfl⟩
  rw [mem_closedBall, dist_zero_right]
  have hu_le : ‖u‖ ≤ MU := by simpa only [mem_closedBall, dist_zero_right] using hMU hu
  have hv_le : ‖v‖ ≤ MV := by simpa only [mem_closedBall, dist_zero_right] using hMV hv
  exact (norm_add_le u v).trans (add_le_add hu_le hv_le)

end KuratowskiChainHelpers

private lemma isChain_image_of_monotoneOn {E : Type*} [PartialOrder E]
    {f : E → E} {S C₀ : Set E}
    (hf : MonotoneOn f S) (hC₀S : C₀ ⊆ S) (hC₀ : IsChain (· ≤ ·) C₀) :
    IsChain (· ≤ ·) (f '' C₀) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
  rcases isChain_areComparable hC₀ hx hy with hle | hge
  · exact Or.inl (hf (hC₀S hx) (hC₀S hy) hle)
  · exact Or.inr (hf (hC₀S hy) (hC₀S hx) hge)

private lemma exists_monotone_or_antitone_subseq_of_chain {E : Type*} [Preorder E] {a : ℕ → E}
    (hchain : ∀ m n, a m ≤ a n ∨ a n ≤ a m) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (Monotone (a ∘ ψ) ∨ Antitone (a ∘ ψ)) := by
  by_cases hpeaks : ∀ n, ∃ k ≥ n, ∀ m ≥ k, a m ≤ a k
  · choose f hf using hpeaks
    let ψ : ℕ → ℕ := Nat.rec (f 0) (fun _ k ↦ f (k + 1))
    have hψ_peak : ∀ n, ∀ m ≥ ψ n, a m ≤ a (ψ n) := by
      intro n
      cases n with
      | zero => exact (hf 0).2
      | succ n => exact (hf (ψ n + 1)).2
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (ψ n)) (hf (ψ n + 1)).1
    have hψ_anti : Antitone (a ∘ ψ) := antitone_nat_of_succ_le fun n ↦
      hψ_peak n (ψ (n + 1)) (hψ_mono (Nat.lt_succ_self n)).le
    exact ⟨ψ, hψ_mono, Or.inr hψ_anti⟩
  · push Not at hpeaks
    obtain ⟨N, hN⟩ := hpeaks
    have hstep : ∀ k ≥ N, ∃ m, k < m ∧ a k ≤ a m := by
      intro k hk
      obtain ⟨m, hkm, hnot⟩ := hN k hk
      have hne : k ≠ m := fun heq ↦ hnot (heq ▸ le_rfl)
      have hlt : k < m := lt_of_le_of_ne hkm hne
      rcases hchain k m with hle | hge
      · exact ⟨m, hlt, hle⟩
      · exact absurd hge hnot
    let step : ℕ → ℕ := fun k ↦ if hk : N ≤ k then (hstep k hk).choose else N
    let ψ : ℕ → ℕ := fun n ↦ (step^[n]) N
    have hψ_ge : ∀ n, N ≤ ψ n := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [show ψ (n + 1) = step (ψ n) from Function.iterate_succ_apply' step n N]
        dsimp [step]
        split_ifs
        exact ih.trans (hstep (ψ n) ih).choose_spec.1.le
    have hψ_succ : ∀ n, ψ n < ψ (n + 1) ∧ a (ψ n) ≤ a (ψ (n + 1)) := by
      intro n
      rw [show ψ (n + 1) = step (ψ n) from Function.iterate_succ_apply' step n N]
      dsimp [step]
      split_ifs
      · exact (hstep (ψ n) (hψ_ge n)).choose_spec
      · exact absurd (hψ_ge n) ‹_›
    exact ⟨ψ, strictMono_nat_of_lt_succ fun n ↦ (hψ_succ n).1,
      Or.inl (monotone_nat_of_le_succ fun n ↦ (hψ_succ n).2)⟩

private lemma isCompact_closure_comp_image_of_kuratowskiMeasure_eq_zero
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] [PartialOrder E]
    (hreg : IsOrderRegular E) {B' W : E → E} {C₀ : Set E}
    (hB'_pcont : IsPartiallyContinuousOn B' univ)
    (hWC₀_chain : IsChain (· ≤ ·) (W '' C₀))
    (hWC₀_bdd : IsBounded (W '' C₀))
    (hWC₀_alpha : kuratowskiMeasure (W '' C₀) = 0) :
    IsCompact (closure ((B' ∘ W) '' C₀)) := by
  refine IsSeqCompact.isCompact fun z hz ↦ ?_
  rcases C₀.eq_empty_or_nonempty with rfl | _hC₀_ne
  · simp only [image_empty, closure_empty, mem_empty_iff_false] at hz
    exact absurd (hz 0) id
  · have hpick : ∀ n : ℕ, ∃ y ∈ W '' C₀, dist (z n) (B' y) < 1 / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨w, ⟨x, hxC, rfl⟩, hdist⟩ :=
        Metric.mem_closure_iff.1 (hz n) (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨W x, ⟨x, hxC, rfl⟩, hdist⟩
    choose y hy_mem hy_dist using hpick
    have hW_cl_comp : IsCompact (closure (W '' C₀)) :=
      (kuratowskiMeasure_eq_zero_iff_isCompact_closure hWC₀_bdd).1 hWC₀_alpha
    obtain ⟨yStar, _, φ, hφ_mono, hφ_lim⟩ :=
      hW_cl_comp.tendsto_subseq fun n ↦ subset_closure (hy_mem n)
    have hchain_y : ∀ m n, (y ∘ φ) m ≤ (y ∘ φ) n ∨ (y ∘ φ) n ≤ (y ∘ φ) m := fun m n ↦
      isChain_areComparable hWC₀_chain (hy_mem (φ m)) (hy_mem (φ n))
    obtain ⟨ψ, hψ_mono, hψ_mon_anti⟩ := exists_monotone_or_antitone_subseq_of_chain hchain_y
    let θ : ℕ → ℕ := φ ∘ ψ
    have hθ_mono : StrictMono θ := hφ_mono.comp hψ_mono
    have hθ_lim : Tendsto (y ∘ θ) atTop (nhds yStar) :=
      hφ_lim.comp hψ_mono.tendsto_atTop
    have hcomp_yStar : ∀ k, AreComparable (y (θ k)) yStar := by
      rcases hψ_mon_anti with hmono | hanti
      · exact fun k ↦ Or.inl (hreg.1 (y ∘ θ) yStar hmono hθ_lim k)
      · exact fun k ↦ Or.inr (hreg.2 (y ∘ θ) yStar hanti hθ_lim k)
    have hB'_lim : Tendsto (fun k ↦ B' (y (θ k))) atTop (nhds (B' yStar)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := hB'_pcont yStar (mem_univ _) ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hθ_lim δ hδ
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [dist_eq_norm]
      exact hball (y (θ k)) (mem_univ _) (hcomp_yStar k)
        (by simpa only [Function.comp_apply, dist_eq_norm] using hN k hk)
    have hz_lim : Tendsto (z ∘ θ) atTop (nhds (B' yStar)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hB'_lim (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have hk₁ : N₁ ≤ k := (le_max_left N₁ N₂).trans hk
      have hk₂ : N₂ ≤ k := (le_max_right N₁ N₂).trans hk
      have h_inv_lt : 1 / ((θ k : ℝ) + 1) < ε / 2 := by
        have hlt1 : 2 / ε < (θ k : ℝ) + 1 := by
          have hle : (N₂ : ℝ) ≤ (θ k : ℝ) := by
            exact_mod_cast hk₂.trans (hθ_mono.id_le k)
          linarith
        rw [div_lt_iff₀ (by positivity)]
        have hmul : 2 < ε * ((θ k : ℝ) + 1) := (div_lt_iff₀' hε).1 hlt1
        linarith
      calc
        dist (z (θ k)) (B' yStar)
            ≤ dist (z (θ k)) (B' (y (θ k))) + dist (B' (y (θ k))) (B' yStar) :=
          dist_triangle _ _ _
        _ < 1 / ((θ k : ℝ) + 1) + ε / 2 := add_lt_add (hy_dist (θ k)) (hN₁ k hk₁)
        _ < ε := by linarith
    exact ⟨B' yStar,
      isClosed_closure.mem_of_tendsto hz_lim (Eventually.of_forall fun k ↦ hz (θ k)),
      θ, hθ_mono, hz_lim⟩

section SectionFourTheorems

variable {E : Type*} [NormedRing E] [CompleteSpace E]
  [PartialOrder E] [OrderClosedTopology E] [IsOrderedAddMonoid E] [PosMulMono E] [MulPosMono E]

omit [OrderClosedTopology E] in
/-- Theorem 4.1 of `arXiv:2301.03336v1`:
let `(E, ≤, ‖·‖)` be an order-regular partially ordered Banach algebra with order-norm
compatibility. Let `A, C, D : E → E` and `B, B' : E → E⁺` be nondecreasing
operators such that:
1. `A, B, C` are partially bounded and partially nonlinear $\mathcal{D}$-Lipschitzian with
   $\mathcal{D}$-functions `ψ_A, ψ_B, ψ_C`;
2. `oneSubInv = (I - D)⁻¹` is a right inverse of `I - D`, is partially nonlinear
   $\mathcal{D}$-Lipschitzian with $\mathcal{D}$-function `ψ_φ`, and `oneSubInv ∘ C` is monotone;
3. `B'` is partially continuous and `C` is partially compact;
4. setting `T = B ∘ oneSubInv ∘ C` and `T' = B' ∘ oneSubInv ∘ C`, there exists `x₀ : E` with
   `x₀ ≤ A x₀ + T x₀ * T' x₀` or `A x₀ + T x₀ * T' x₀ ≤ x₀`.
If `T'` is bounded on `E` and `‖T'(E)‖ * ψ_B (ψ_φ (ψ_C r)) + ψ_A r < r` for all `r > 0`, then the
$2 \times 2$ block operator matrix $\begin{pmatrix} A & B \cdot B' \\ C & D \end{pmatrix}$ has a
fixed point `(x^*, y^*) : E × E`. -/
theorem exists_fixedPoint_blockMatrix_of_compact {A B B' C D oneSubInv : E → E}
    {ψ_A ψ_B ψ_C ψ_φ : ℝ → ℝ}
    (hreg : IsOrderRegular E) (hcompat : IsOrderNormCompatible E)
    (hB_pos : IsPositiveOperatorOn B univ) (hB'_pos : IsPositiveOperatorOn B' univ)
    (hA_mono : Monotone A) (hB_mono : Monotone B) (hB'_mono : Monotone B') (hC_mono : Monotone C)
    (hA_pbdd : IsPartiallyBoundedOn A univ) (hB_pbdd : IsPartiallyBoundedOn B univ)
    (hC_pbdd : IsPartiallyBoundedOn C univ)
    (hA_lip : IsPartiallyDLipschitzOn ψ_A A univ) (hB_lip : IsPartiallyDLipschitzOn ψ_B B univ)
    (hC_lip : IsPartiallyDLipschitzOn ψ_C C univ)
    (hinv_right : ∀ z : E, oneSubInv z - D (oneSubInv z) = z)
    (hinv_lip : IsPartiallyDLipschitzOn ψ_φ oneSubInv univ)
    (hinvC_mono : Monotone (oneSubInv ∘ C))
    (hB'_pcont : IsPartiallyContinuousOn B' univ) (hC_pcomp : IsPartiallyCompactOn C univ)
    (hT'_bdd : IsBounded ((B' ∘ oneSubInv ∘ C) '' univ))
    (hx₀ : ∃ x₀ : E,
      x₀ ≤ A x₀ + (B ∘ oneSubInv ∘ C) x₀ * (B' ∘ oneSubInv ∘ C) x₀ ∨
        A x₀ + (B ∘ oneSubInv ∘ C) x₀ * (B' ∘ oneSubInv ∘ C) x₀ ≤ x₀)
    (hcontr : ∀ r > 0,
      setNorm ((B' ∘ oneSubInv ∘ C) '' univ) * ψ_B (ψ_φ (ψ_C r)) + ψ_A r < r) :
    ∃ p : E × E, IsBlockMatrixFixedPt A B B' C D p := by
  let W : E → E := oneSubInv ∘ C
  let T : E → E := B ∘ W
  let T' : E → E := B' ∘ W
  let F : E → E := fun x ↦ A x + T x * T' x
  let M := setNorm (T' '' univ)
  let ψ : ℝ → ℝ := fun r ↦ M * ψ_B (ψ_φ (ψ_C r)) + ψ_A r
  have hψ : IsDFunction ψ :=
    ((hB_lip.1.comp (hinv_lip.1.comp hC_lip.1)).const_mul (setNorm_nonneg _)).add hA_lip.1
  have hF_mono : Monotone F := by
    intro x₁ x₂ hle
    have hW : W x₁ ≤ W x₂ := hinvC_mono hle
    have hT : T x₁ ≤ T x₂ := hB_mono hW
    have hT' : T' x₁ ≤ T' x₂ := hB'_mono hW
    exact add_le_add (hA_mono hle)
      (mul_le_mul_of_mem_positiveCone (hB_pos (mem_univ _)) (hB'_pos (mem_univ _))
        (hB_pos (mem_univ _)) (hB'_pos (mem_univ _)) hT hT')
  have hW_lip : IsPartiallyDLipschitzOn (ψ_φ ∘ ψ_C) W univ := by
    refine ⟨hinv_lip.1.comp hC_lip.1, fun x _ y _ hcomp ↦ ?_⟩
    have hC_comp : AreComparable (C x) (C y) := by
      rcases hcomp with hle | hge
      · exact Or.inl (hC_mono hle)
      · exact Or.inr (hC_mono hge)
    calc
      ‖W x - W y‖ ≤ ψ_φ ‖C x - C y‖ := hinv_lip.2 (C x) (mem_univ _) (C y) (mem_univ _) hC_comp
      _ ≤ ψ_φ (ψ_C ‖x - y‖) :=
        hinv_lip.1.monotoneOn (norm_nonneg _) (hC_lip.1.nonneg (norm_nonneg _))
          (hC_lip.2 x (mem_univ _) y (mem_univ _) hcomp)
  have hT_lip : IsPartiallyDLipschitzOn (ψ_B ∘ ψ_φ ∘ ψ_C) T univ := by
    refine ⟨hB_lip.1.comp hW_lip.1, fun x _ y _ hcomp ↦ ?_⟩
    have hW_comp : AreComparable (W x) (W y) := by
      rcases hcomp with hle | hge
      · exact Or.inl (hinvC_mono hle)
      · exact Or.inr (hinvC_mono hge)
    calc
      ‖T x - T y‖ ≤ ψ_B ‖W x - W y‖ := hB_lip.2 (W x) (mem_univ _) (W y) (mem_univ _) hW_comp
      _ ≤ ψ_B ((ψ_φ ∘ ψ_C) ‖x - y‖) :=
        hB_lip.1.monotoneOn (norm_nonneg _) (hW_lip.1.nonneg (norm_nonneg _))
          (hW_lip.2 x (mem_univ _) y (mem_univ _) hcomp)
  have hF_pcont : IsPartiallyContinuousOn F univ := by
    intro a _ ε hε
    let ψ_T := ψ_B ∘ ψ_φ ∘ ψ_C
    have hψ_T : IsDFunction ψ_T := hT_lip.1
    have hright_A : Tendsto ψ_A (nhdsWithin 0 (Ici 0)) (nhds 0) := by
      simpa only [hA_lip.1.map_zero] using hA_lip.1.tendsto_nhdsWithin_Ici le_rfl
    have hright_T : Tendsto ψ_T (nhdsWithin 0 (Ici 0)) (nhds 0) := by
      simpa only [hψ_T.map_zero] using hψ_T.tendsto_nhdsWithin_Ici le_rfl
    have hright_W : Tendsto (ψ_φ ∘ ψ_C) (nhdsWithin 0 (Ici 0)) (nhds 0) := by
      simpa only [hW_lip.1.map_zero] using hW_lip.1.tendsto_nhdsWithin_Ici le_rfl
    let cT := ‖T a‖ + 1
    have hcT : 0 < cT := by positivity
    obtain ⟨δ_B', hδ_B', hB'_ball⟩ := hB'_pcont (W a) (mem_univ _) (ε / (3 * cT))
      (div_pos hε (by positivity))
    have hevA : ∀ᶠ r in nhdsWithin 0 (Ici 0), ψ_A r < ε / 3 :=
      (tendsto_order.1 hright_A).2 (ε / 3) (by positivity)
    have hevT : ∀ᶠ r in nhdsWithin 0 (Ici 0), ψ_T r < ε / (3 * (M + 1)) :=
      (tendsto_order.1 hright_T).2 (ε / (3 * (M + 1))) (div_pos hε (by
        have := setNorm_nonneg (T' '' univ); positivity))
    have hevW : ∀ᶠ r in nhdsWithin 0 (Ici 0), (ψ_φ ∘ ψ_C) r < δ_B' :=
      (tendsto_order.1 hright_W).2 δ_B' hδ_B'
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hevA hevT hevW
    obtain ⟨δ₁, hδ₁, hball₁⟩ := hevA
    obtain ⟨δ₂, hδ₂, hball₂⟩ := hevT
    obtain ⟨δ₃, hδ₃, hball₃⟩ := hevW
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun x _ hcomp hxa ↦ ?_⟩
    have hdist0 : ∀ {δ : ℝ}, ‖x - a‖ < δ → dist ‖x - a‖ 0 < δ := by
      intro δ hlt
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hA_lt : ‖A x - A a‖ < ε / 3 :=
      (hA_lip.2 x (mem_univ _) a (mem_univ _) hcomp).trans_lt
        (hball₁ (hdist0 (hxa.trans_le (min_le_left _ _))) (mem_Ici.2 (norm_nonneg _)))
    have hT_lt : ‖T x - T a‖ < ε / (3 * (M + 1)) :=
      (hT_lip.2 x (mem_univ _) a (mem_univ _) hcomp).trans_lt
        (hball₂ (hdist0 (hxa.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
          (mem_Ici.2 (norm_nonneg _)))
    have hW_comp : AreComparable (W x) (W a) := by
      rcases hcomp with hle | hge
      · exact Or.inl (hinvC_mono hle)
      · exact Or.inr (hinvC_mono hge)
    have hW_lt : ‖W x - W a‖ < δ_B' :=
      (hW_lip.2 x (mem_univ _) a (mem_univ _) hcomp).trans_lt
        (hball₃ (hdist0 (hxa.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
          (mem_Ici.2 (norm_nonneg _)))
    have hT'_lt : ‖T' x - T' a‖ < ε / (3 * cT) :=
      hB'_ball (W x) (mem_univ _) hW_comp hW_lt
    have hT'x_le : ‖T' x‖ ≤ M + 1 := by
      have := norm_le_setNorm hT'_bdd ⟨x, mem_univ _, rfl⟩
      linarith
    have hsplit : F x - F a = (A x - A a) + (T x - T a) * T' x + T a * (T' x - T' a) := by
      dsimp [F]; rw [sub_mul, mul_sub]; abel
    have hterm₂ : ‖(T x - T a) * T' x‖ < ε / 3 := by
      calc
        ‖(T x - T a) * T' x‖ ≤ ‖T x - T a‖ * ‖T' x‖ := norm_mul_le _ _
        _ ≤ ‖T x - T a‖ * (M + 1) := mul_le_mul_of_nonneg_left hT'x_le (norm_nonneg _)
        _ < (ε / (3 * (M + 1))) * (M + 1) := by
          have hM1 : 0 < M + 1 := by linarith [setNorm_nonneg (T' '' univ)]
          exact mul_lt_mul_of_pos_right hT_lt hM1
        _ = ε / 3 := by
          have hM1 : M + 1 ≠ 0 := by linarith [setNorm_nonneg (T' '' univ)]
          field_simp [hM1]
    have hterm₃ : ‖T a * (T' x - T' a)‖ < ε / 3 := by
      calc
        ‖T a * (T' x - T' a)‖ ≤ ‖T a‖ * ‖T' x - T' a‖ := norm_mul_le _ _
        _ ≤ cT * ‖T' x - T' a‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < cT * (ε / (3 * cT)) := mul_lt_mul_of_pos_left hT'_lt hcT
        _ = ε / 3 := by field_simp [hcT.ne']
    calc
      ‖F x - F a‖ ≤ ‖(A x - A a) + (T x - T a) * T' x‖ + ‖T a * (T' x - T' a)‖ := by
        rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖A x - A a‖ + ‖(T x - T a) * T' x‖ + ‖T a * (T' x - T' a)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hA_lt hterm₂) hterm₃
      _ = ε := by ring
  have hF_sub_gen : ∀ C₀ : Set E, F '' C₀ ⊆ A '' C₀ + T '' C₀ * T' '' C₀ := by
    intro C₀
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨A x, ⟨x, hx, rfl⟩, T x * T' x, ⟨T x, ⟨x, hx, rfl⟩, T' x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  have hF_pbdd : IsPartiallyBoundedOn F univ := by
    intro C₀ _ hC₀
    have hAC₀ : IsBounded (A '' C₀) := hA_pbdd C₀ (subset_univ _) hC₀
    have hWC₀_chain : IsChain (· ≤ ·) (W '' C₀) :=
      isChain_image_of_monotoneOn (hinvC_mono.monotoneOn _) (subset_univ _) hC₀
    have hTC₀ : IsBounded (T '' C₀) := by
      have : T '' C₀ = B '' (W '' C₀) := image_comp B W C₀
      rw [this]
      exact hB_pbdd (W '' C₀) (subset_univ _) hWC₀_chain
    have hT'C₀ : IsBounded (T' '' C₀) := hT'_bdd.subset (image_mono (subset_univ _))
    exact (isBounded_add_of_isBounded hAC₀ (isBounded_mul_of_isBounded hTC₀ hT'C₀)).subset
      (hF_sub_gen C₀)
  have hF_setcon : IsPartiallyDSetContractionOn ψ F univ := by
    refine ⟨⟨hψ, hF_mono.monotoneOn univ, fun C₀ _ hC₀ hC₀_bdd ↦
      ⟨hF_pbdd C₀ (subset_univ _) hC₀, ?_⟩⟩, hcontr⟩
    rcases C₀.eq_empty_or_nonempty with rfl | hC₀_ne
    · simp [kuratowskiMeasure_empty, hψ.map_zero]
    have hAC₀_bdd : IsBounded (A '' C₀) := hA_pbdd C₀ (subset_univ _) hC₀
    have hCC₀_bdd : IsBounded (C '' C₀) := hC_pbdd C₀ (subset_univ _) hC₀
    have hCC₀_chain : IsChain (· ≤ ·) (C '' C₀) :=
      isChain_image_of_monotoneOn (hC_mono.monotoneOn _) (subset_univ _) hC₀
    have hCC₀_alpha : kuratowskiMeasure (C '' C₀) = 0 :=
      (kuratowskiMeasure_eq_zero_iff_isCompact_closure hCC₀_bdd).2
        (hC_pcomp C₀ (subset_univ _) hC₀)
    have hWC₀_chain : IsChain (· ≤ ·) (W '' C₀) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
      rcases isChain_areComparable hC₀ hx hy with hle | hge
      · exact Or.inl (hinvC_mono hle)
      · exact Or.inr (hinvC_mono hge)
    have hWC₀_bdd : IsBounded (W '' C₀) := by
      obtain ⟨x₀, hx₀C⟩ := hC₀_ne
      obtain ⟨R₀, hR₀⟩ := hC₀_bdd.subset_closedBall x₀
      rw [Metric.isBounded_iff_subset_closedBall (W x₀)]
      refine ⟨(ψ_φ ∘ ψ_C) R₀, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_closedBall, dist_eq_norm]
      have hxR : ‖x - x₀‖ ≤ R₀ := by simpa [dist_eq_norm] using hR₀ hx
      have hR0_nn : 0 ≤ R₀ := (norm_nonneg _).trans hxR
      exact (hW_lip.2 x (mem_univ _) x₀ (mem_univ _)
        (isChain_areComparable hC₀ hx hx₀C)).trans
        (hW_lip.1.monotoneOn (norm_nonneg _) hR0_nn hxR)
    have hTC₀_bdd : IsBounded (T '' C₀) := by
      have : T '' C₀ = B '' (W '' C₀) := image_comp B W C₀
      rw [this]
      exact hB_pbdd (W '' C₀) (subset_univ _) hWC₀_chain
    have hWC₀_alpha : kuratowskiMeasure (W '' C₀) = 0 := by
      refine le_antisymm ?_ (kuratowskiMeasure_nonneg hWC₀_bdd)
      have hW_eq : W '' C₀ = oneSubInv '' (C '' C₀) := image_comp oneSubInv C C₀
      rw [hW_eq]
      calc
        kuratowskiMeasure (oneSubInv '' (C '' C₀)) ≤ ψ_φ (kuratowskiMeasure (C '' C₀)) :=
          kuratowskiMeasure_image_le_of_isPartiallyDLipschitzOn hinv_lip (subset_univ _)
            hCC₀_chain hCC₀_bdd
        _ = 0 := by rw [hCC₀_alpha, hinv_lip.1.map_zero]
    have hT'C₀_bdd : IsBounded (T' '' C₀) := hT'_bdd.subset (image_mono (subset_univ _))
    have hT'C₀_alpha : kuratowskiMeasure (T' '' C₀) = 0 :=
      (kuratowskiMeasure_eq_zero_iff_isCompact_closure hT'C₀_bdd).2
        (isCompact_closure_comp_image_of_kuratowskiMeasure_eq_zero
          hreg hB'_pcont hWC₀_chain hWC₀_bdd hWC₀_alpha)
    have hTC₀_alpha : kuratowskiMeasure (T '' C₀) ≤ (ψ_B ∘ ψ_φ ∘ ψ_C) (kuratowskiMeasure C₀) :=
      kuratowskiMeasure_image_le_of_isPartiallyDLipschitzOn hT_lip (subset_univ _) hC₀ hC₀_bdd
    have hAC₀_alpha : kuratowskiMeasure (A '' C₀) ≤ ψ_A (kuratowskiMeasure C₀) :=
      kuratowskiMeasure_image_le_of_isPartiallyDLipschitzOn hA_lip (subset_univ _) hC₀ hC₀_bdd
    have hprod_bdd : IsBounded (T '' C₀ * T' '' C₀) :=
      isBounded_mul_of_isBounded hTC₀_bdd hT'C₀_bdd
    have hM_le : setNorm (T' '' C₀) ≤ M :=
      setNorm_mono (hC₀_ne.image T') hT'_bdd (image_mono (subset_univ _))
    calc
      kuratowskiMeasure (F '' C₀)
          ≤ kuratowskiMeasure (A '' C₀ + T '' C₀ * T' '' C₀) :=
        kuratowskiMeasure_mono (hF_sub_gen C₀) (isBounded_add_of_isBounded hAC₀_bdd hprod_bdd)
      _ ≤ kuratowskiMeasure (A '' C₀) + kuratowskiMeasure (T '' C₀ * T' '' C₀) :=
        kuratowskiMeasure_add_le hAC₀_bdd hprod_bdd
      _ ≤ kuratowskiMeasure (A '' C₀) +
            (setNorm (T' '' C₀) * kuratowskiMeasure (T '' C₀) +
              setNorm (T '' C₀) * kuratowskiMeasure (T' '' C₀)) :=
        add_le_add le_rfl (kuratowskiMeasure_mul_le hTC₀_bdd hT'C₀_bdd)
      _ = kuratowskiMeasure (A '' C₀) + setNorm (T' '' C₀) * kuratowskiMeasure (T '' C₀) := by
        rw [hT'C₀_alpha, mul_zero, add_zero]
      _ ≤ ψ_A (kuratowskiMeasure C₀) + M * (ψ_B ∘ ψ_φ ∘ ψ_C) (kuratowskiMeasure C₀) :=
        add_le_add hAC₀_alpha (mul_le_mul hM_le hTC₀_alpha
          (kuratowskiMeasure_nonneg hTC₀_bdd) (setNorm_nonneg _))
      _ = ψ (kuratowskiMeasure C₀) := by dsimp [ψ]; ring
  obtain ⟨x₀, hx₀_ineq⟩ := hx₀
  obtain ⟨xStar, _, hxStarFix, _, _⟩ :=
    exists_fixedPoint_of_isPartiallyDSetContraction isClosed_univ
    hreg (hcompat.on univ) (mapsTo_univ F univ) (hF_mono.monotoneOn univ) hF_pcont hF_pbdd hF_setcon
    (mem_univ x₀) hx₀_ineq
  refine ⟨(xStar, oneSubInv (C xStar)), ?_, ?_⟩
  · exact hxStarFix.symm
  · exact sub_eq_iff_eq_add.1 (hinv_right (C xStar))

end SectionFourTheorems

section ContractionInverse

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Lipschitz estimate `‖x₁ - x₂‖ ≤ (1 - k)⁻¹ * ‖(x₁ - D x₁) - (x₂ - D x₂)‖` for a contraction
`D` with constant `k < 1`. -/
theorem norm_sub_le_inv_one_sub_of_contractingWith {k : ℝ≥0} {D : E → E}
    (hD : ContractingWith k D) (x₁ x₂ : E) :
    ‖x₁ - x₂‖ ≤ (1 - (k : ℝ))⁻¹ * ‖(x₁ - D x₁) - (x₂ - D x₂)‖ := by
  have hk1 : (k : ℝ) < 1 := NNReal.coe_lt_one.2 hD.1
  have h1k : 0 < 1 - (k : ℝ) := sub_pos.2 hk1
  have hD_lip : ‖D x₁ - D x₂‖ ≤ (k : ℝ) * ‖x₁ - x₂‖ := by
    simpa only [dist_eq_norm] using LipschitzWith.dist_le_mul hD.2 x₁ x₂
  have htri : ‖x₁ - x₂‖ ≤ ‖(x₁ - D x₁) - (x₂ - D x₂)‖ + ‖D x₁ - D x₂‖ := by
    have hsplit : x₁ - x₂ = ((x₁ - D x₁) - (x₂ - D x₂)) + (D x₁ - D x₂) := by abel
    rw [hsplit]
    exact norm_add_le _ _
  have hle : (1 - (k : ℝ)) * ‖x₁ - x₂‖ ≤ ‖(x₁ - D x₁) - (x₂ - D x₂)‖ := by linarith
  calc
    ‖x₁ - x₂‖ = (1 - (k : ℝ))⁻¹ * ((1 - (k : ℝ)) * ‖x₁ - x₂‖) := by
      field_simp [h1k.ne']
    _ ≤ (1 - (k : ℝ))⁻¹ * ‖(x₁ - D x₁) - (x₂ - D x₂)‖ :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.2 h1k.le)

/-- Remark 4.1 of `arXiv:2301.03336v1` (unique solvability):
if `D : E → E` is a contraction with constant `k < 1`, then for every `y : E`, `x - D x = y` admits
a unique solution `x : E`. -/
theorem existsUnique_oneSubInv_of_contractingWith {k : ℝ≥0} {D : E → E}
    (hD : ContractingWith k D) (y : E) :
    ∃! x : E, x - D x = y := by
  let g : E → E := fun x ↦ y + D x
  have hg : ContractingWith k g := by
    refine ⟨hD.1, fun x₁ x₂ ↦ ?_⟩
    simpa [g, eDist_eq_eNorm_sub, add_sub_add_left_eq_sub] using hD.2 x₁ x₂
  obtain ⟨xStar, hxStarFix, _⟩ := hg.exists_fixedPoint 0 (by simp)
  have hxStarEq : xStar - D xStar = y := sub_eq_iff_eq_add.2 hxStarFix.symm
  refine ⟨xStar, hxStarEq, fun x hx ↦ ?_⟩
  have h0 : ‖x - xStar‖ ≤ 0 := by
    calc
      ‖x - xStar‖ ≤ (1 - (k : ℝ))⁻¹ * ‖(x - D x) - (xStar - D xStar)‖ :=
        norm_sub_le_inv_one_sub_of_contractingWith hD x xStar
      _ = 0 := by rw [hx, hxStarEq, sub_self, norm_zero, mul_zero]
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _)))

/-- Global right-and-left inverse `(I - D)⁻¹ : E → E` of `I - D` for a contraction `D`. -/
noncomputable def oneSubInvOfContracting {k : ℝ≥0} {D : E → E}
    (hD : ContractingWith k D) (y : E) : E :=
  (existsUnique_oneSubInv_of_contractingWith hD y).choose

/-- Defining property `(I - D) ((I - D)⁻¹ y) = y`. -/
theorem oneSubInvOfContracting_spec {k : ℝ≥0} {D : E → E}
    (hD : ContractingWith k D) (y : E) :
    oneSubInvOfContracting hD y - D (oneSubInvOfContracting hD y) = y :=
  (existsUnique_oneSubInv_of_contractingWith hD y).choose_spec.1

/-- Left-inverse property `(I - D)⁻¹ (x - D x) = x`. -/
theorem oneSubInvOfContracting_left_inv {k : ℝ≥0} {D : E → E}
    (hD : ContractingWith k D) (x : E) :
    oneSubInvOfContracting hD (x - D x) = x :=
  ((existsUnique_oneSubInv_of_contractingWith hD (x - D x)).choose_spec.2 x rfl).symm

/-- If `D : E → E` is a monotone contraction on an order-regular Banach space, then
`(I - D)⁻¹` is monotone. -/
theorem monotone_oneSubInvOfContracting [PartialOrder E] [IsOrderedAddMonoid E]
    {k : ℝ≥0} {D : E → E} (hreg : IsOrderRegular E) (hD_mono : Monotone D)
    (hD_con : ContractingWith k D) :
    Monotone (oneSubInvOfContracting hD_con) := by
  intro z₁ z₂ hz
  let y₁ := oneSubInvOfContracting hD_con z₁
  let y₂ := oneSubInvOfContracting hD_con z₂
  let G₂ : E → E := fun y ↦ z₂ + D y
  have hG₂ : ContractingWith k G₂ := by
    refine ⟨hD_con.1, fun x₁ x₂ ↦ ?_⟩
    simpa [G₂, eDist_eq_eNorm_sub, add_sub_add_left_eq_sub] using hD_con.2 x₁ x₂
  have hG₂_mono : Monotone G₂ := fun _ _ hab ↦ add_le_add le_rfl (hD_mono hab)
  have hy₁_le : y₁ ≤ G₂ y₁ := by
    have hy₁_eq : y₁ = z₁ + D y₁ := sub_eq_iff_eq_add.1 (oneSubInvOfContracting_spec hD_con z₁)
    calc
      y₁ = z₁ + D y₁ := hy₁_eq
      _ ≤ z₂ + D y₁ := add_le_add hz le_rfl
  have hiter_mono : Monotone (fun n ↦ (G₂^[n]) y₁) :=
    monotone_nat_of_le_succ fun n ↦ by
      induction n with
      | zero => simpa using hy₁_le
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hG₂_mono ih
  obtain ⟨w, hwFix, hwLim, _⟩ := hG₂.exists_fixedPoint y₁ (by simp)
  have hw_eq : w = y₂ := by
    have hw_sub : w - D w = z₂ := sub_eq_iff_eq_add.2 hwFix.symm
    have hinv := oneSubInvOfContracting_left_inv hD_con w
    rw [hw_sub] at hinv
    exact hinv.symm
  rw [hw_eq] at hwLim
  exact hreg.1 (fun n ↦ (G₂^[n]) y₁) y₂ hiter_mono hwLim 0

omit [CompleteSpace E] in
/-- Remark 4.1 of `arXiv:2301.03336v1`:
if `D` is a contraction with constant `k < 1` and `oneSubInv` is a right inverse of `I - D`, then
`oneSubInv` is partially nonlinear $\mathcal{D}$-Lipschitzian with $\mathcal{D}$-function
`r ↦ (1 - k)⁻¹ * r`. -/
theorem isPartiallyDLipschitz_oneSubInv [PartialOrder E] {k : ℝ≥0} {D oneSubInv : E → E}
    (hD : ContractingWith k D) (hinv : ∀ z : E, oneSubInv z - D (oneSubInv z) = z) :
    IsPartiallyDLipschitzOn (fun r ↦ (1 - (k : ℝ))⁻¹ * r) oneSubInv univ := by
  have hk1 : (k : ℝ) < 1 := NNReal.coe_lt_one.2 hD.1
  have h1k_nn : 0 ≤ (1 - (k : ℝ))⁻¹ := inv_nonneg.2 (sub_nonneg.2 hk1.le)
  refine ⟨isDFunction_const_mul_id h1k_nn, fun y₁ _ y₂ _ _ ↦ ?_⟩
  have h := norm_sub_le_inv_one_sub_of_contractingWith hD (oneSubInv y₁) (oneSubInv y₂)
  rwa [hinv y₁, hinv y₂] at h

omit [CompleteSpace E] in
/-- Composition form of Remark 4.1: `oneSubInv ∘ C` is partially nonlinear
$\mathcal{D}$-Lipschitzian on `S` with $\mathcal{D}$-function `r ↦ (1 - k)⁻¹ * ψ_C r`. -/
theorem isPartiallyDLipschitz_oneSubInv_comp [PartialOrder E] {k : ℝ≥0} {D oneSubInv C : E → E}
    {S : Set E} {ψ_C : ℝ → ℝ}
    (hD : ContractingWith k D) (hinv : ∀ z : E, oneSubInv z - D (oneSubInv z) = z)
    (hC_lip : IsPartiallyDLipschitzOn ψ_C C S) :
    IsPartiallyDLipschitzOn (fun r ↦ (1 - (k : ℝ))⁻¹ * ψ_C r) (oneSubInv ∘ C) S := by
  have hk1 : (k : ℝ) < 1 := NNReal.coe_lt_one.2 hD.1
  have h1k_nn : 0 ≤ (1 - (k : ℝ))⁻¹ := inv_nonneg.2 (sub_nonneg.2 hk1.le)
  refine ⟨hC_lip.1.const_mul h1k_nn, fun x hx y hy hcomp ↦ ?_⟩
  have h := norm_sub_le_inv_one_sub_of_contractingWith hD (oneSubInv (C x)) (oneSubInv (C y))
  rw [hinv (C x), hinv (C y)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hC_lip.2 x hx y hy hcomp) h1k_nn)

end ContractionInverse

section SectionFourCorollariesAndTheoremTwo

variable {E : Type*} [NormedRing E] [CompleteSpace E]
  [PartialOrder E] [OrderClosedTopology E] [IsOrderedAddMonoid E] [PosMulMono E] [MulPosMono E]

omit [OrderClosedTopology E] in
/-- Corollary 4.1 of `arXiv:2301.03336v1`:
specialization of Theorem 4.1 when `D` is a contraction with constant `k < 1`
and `(I - D)⁻¹ ∘ C` is nondecreasing. -/
theorem exists_fixedPoint_blockMatrix_of_contraction {k : ℝ≥0} {A B B' C D : E → E}
    {ψ_A ψ_B ψ_C : ℝ → ℝ}
    (hreg : IsOrderRegular E) (hcompat : IsOrderNormCompatible E)
    (hB_pos : IsPositiveOperatorOn B univ) (hB'_pos : IsPositiveOperatorOn B' univ)
    (hA_mono : Monotone A) (hB_mono : Monotone B) (hB'_mono : Monotone B') (hC_mono : Monotone C)
    (hA_pbdd : IsPartiallyBoundedOn A univ) (hB_pbdd : IsPartiallyBoundedOn B univ)
    (hC_pbdd : IsPartiallyBoundedOn C univ)
    (hA_lip : IsPartiallyDLipschitzOn ψ_A A univ) (hB_lip : IsPartiallyDLipschitzOn ψ_B B univ)
    (hC_lip : IsPartiallyDLipschitzOn ψ_C C univ)
    (hD_con : ContractingWith k D)
    (hinvC_mono : Monotone (oneSubInvOfContracting hD_con ∘ C))
    (hB'_pcont : IsPartiallyContinuousOn B' univ) (hC_pcomp : IsPartiallyCompactOn C univ)
    (hT'_bdd : IsBounded ((B' ∘ oneSubInvOfContracting hD_con ∘ C) '' univ))
    (hx₀ : ∃ x₀ : E,
      x₀ ≤ A x₀ + (B ∘ oneSubInvOfContracting hD_con ∘ C) x₀ *
          (B' ∘ oneSubInvOfContracting hD_con ∘ C) x₀ ∨
        A x₀ + (B ∘ oneSubInvOfContracting hD_con ∘ C) x₀ *
          (B' ∘ oneSubInvOfContracting hD_con ∘ C) x₀ ≤ x₀)
    (hcontr : ∀ r > 0,
      setNorm ((B' ∘ oneSubInvOfContracting hD_con ∘ C) '' univ) *
        ψ_B ((1 - (k : ℝ))⁻¹ * ψ_C r) + ψ_A r < r) :
    ∃ p : E × E, IsBlockMatrixFixedPt A B B' C D p :=
  exists_fixedPoint_blockMatrix_of_compact hreg hcompat hB_pos hB'_pos
    hA_mono hB_mono hB'_mono hC_mono hA_pbdd hB_pbdd hC_pbdd hA_lip hB_lip hC_lip
    (oneSubInvOfContracting_spec hD_con)
    (isPartiallyDLipschitz_oneSubInv hD_con (oneSubInvOfContracting_spec hD_con))
    hinvC_mono hB'_pcont hC_pcomp hT'_bdd hx₀ hcontr

omit [OrderClosedTopology E] in
/-- Corollary 4.2 of `arXiv:2301.03336v1` (Dhage `\cite{dhage1}`):
existence of a fixed point `x^* = A x^* + B x^* * B' x^*` in a partially ordered Banach algebra
when `A, B` are partially bounded and partially nonlinear $\mathcal{D}$-Lipschitzian, `B'` is
partially continuous and partially compact with `B'(E)` bounded, and
`‖B'(E)‖ * ψ_B r + ψ_A r < r` for `r > 0`. -/
theorem exists_fixedPoint_add_mul_of_partiallyCompact {A B B' : E → E} {ψ_A ψ_B : ℝ → ℝ}
    (hreg : IsOrderRegular E) (hcompat : IsOrderNormCompatible E)
    (hB_pos : IsPositiveOperatorOn B univ) (hB'_pos : IsPositiveOperatorOn B' univ)
    (hA_mono : Monotone A) (hB_mono : Monotone B) (hB'_mono : Monotone B')
    (hA_pbdd : IsPartiallyBoundedOn A univ) (hB_pbdd : IsPartiallyBoundedOn B univ)
    (hA_lip : IsPartiallyDLipschitzOn ψ_A A univ) (hB_lip : IsPartiallyDLipschitzOn ψ_B B univ)
    (hB'_pcont : IsPartiallyContinuousOn B' univ) (hB'_pcomp : IsPartiallyCompactOn B' univ)
    (hB'_bdd : IsBounded (B' '' univ))
    (hx₀ : ∃ x₀ : E, x₀ ≤ A x₀ + B x₀ * B' x₀ ∨ A x₀ + B x₀ * B' x₀ ≤ x₀)
    (hcontr : ∀ r > 0, setNorm (B' '' univ) * ψ_B r + ψ_A r < r) :
    ∃ xStar : E, xStar = A xStar + B xStar * B' xStar := by
  let F : E → E := fun x ↦ A x + B x * B' x
  let M := setNorm (B' '' univ)
  let ψ : ℝ → ℝ := fun r ↦ M * ψ_B r + ψ_A r
  have hψ : IsDFunction ψ := (hB_lip.1.const_mul (setNorm_nonneg _)).add hA_lip.1
  have hF_mono : Monotone F := fun x₁ x₂ hle ↦ add_le_add (hA_mono hle)
    (mul_le_mul_of_mem_positiveCone (hB_pos (mem_univ _)) (hB'_pos (mem_univ _))
      (hB_pos (mem_univ _)) (hB'_pos (mem_univ _)) (hB_mono hle) (hB'_mono hle))
  have hF_pcont : IsPartiallyContinuousOn F univ := by
    intro a _ ε hε
    have hright_A : Tendsto ψ_A (nhdsWithin 0 (Ici 0)) (nhds 0) := by
      simpa only [hA_lip.1.map_zero] using hA_lip.1.tendsto_nhdsWithin_Ici le_rfl
    have hright_B : Tendsto ψ_B (nhdsWithin 0 (Ici 0)) (nhds 0) := by
      simpa only [hB_lip.1.map_zero] using hB_lip.1.tendsto_nhdsWithin_Ici le_rfl
    let cB := ‖B a‖ + 1
    have hcB : 0 < cB := by positivity
    obtain ⟨δ_B', hδ_B', hB'_ball⟩ := hB'_pcont a (mem_univ _) (ε / (3 * cB))
      (div_pos hε (by positivity))
    have hevA : ∀ᶠ r in nhdsWithin 0 (Ici 0), ψ_A r < ε / 3 :=
      (tendsto_order.1 hright_A).2 (ε / 3) (by positivity)
    have hevB : ∀ᶠ r in nhdsWithin 0 (Ici 0), ψ_B r < ε / (3 * (M + 1)) :=
      (tendsto_order.1 hright_B).2 (ε / (3 * (M + 1))) (div_pos hε (by
        have := setNorm_nonneg (B' '' univ); positivity))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hevA hevB
    obtain ⟨δ₁, hδ₁, hball₁⟩ := hevA
    obtain ⟨δ₂, hδ₂, hball₂⟩ := hevB
    refine ⟨min δ₁ (min δ₂ δ_B'), lt_min hδ₁ (lt_min hδ₂ hδ_B'), fun x _ hcomp hxa ↦ ?_⟩
    have hdist0 : ∀ {δ : ℝ}, ‖x - a‖ < δ → dist ‖x - a‖ 0 < δ := by
      intro δ hlt
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hA_lt : ‖A x - A a‖ < ε / 3 :=
      (hA_lip.2 x (mem_univ _) a (mem_univ _) hcomp).trans_lt
        (hball₁ (hdist0 (hxa.trans_le (min_le_left _ _))) (mem_Ici.2 (norm_nonneg _)))
    have hB_lt : ‖B x - B a‖ < ε / (3 * (M + 1)) :=
      (hB_lip.2 x (mem_univ _) a (mem_univ _) hcomp).trans_lt
        (hball₂ (hdist0 (hxa.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
          (mem_Ici.2 (norm_nonneg _)))
    have hB'_lt : ‖B' x - B' a‖ < ε / (3 * cB) :=
      hB'_ball x (mem_univ _) hcomp (hxa.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hB'x_le : ‖B' x‖ ≤ M + 1 := by
      have := norm_le_setNorm hB'_bdd ⟨x, mem_univ _, rfl⟩
      linarith
    have hsplit : F x - F a = (A x - A a) + (B x - B a) * B' x + B a * (B' x - B' a) := by
      dsimp [F]; rw [sub_mul, mul_sub]; abel
    have hterm₂ : ‖(B x - B a) * B' x‖ < ε / 3 := by
      calc
        ‖(B x - B a) * B' x‖ ≤ ‖B x - B a‖ * ‖B' x‖ := norm_mul_le _ _
        _ ≤ ‖B x - B a‖ * (M + 1) := mul_le_mul_of_nonneg_left hB'x_le (norm_nonneg _)
        _ < (ε / (3 * (M + 1))) * (M + 1) := by
          have hM1 : 0 < M + 1 := by linarith [setNorm_nonneg (B' '' univ)]
          exact mul_lt_mul_of_pos_right hB_lt hM1
        _ = ε / 3 := by
          have hM1 : M + 1 ≠ 0 := by linarith [setNorm_nonneg (B' '' univ)]
          field_simp [hM1]
    have hterm₃ : ‖B a * (B' x - B' a)‖ < ε / 3 := by
      calc
        ‖B a * (B' x - B' a)‖ ≤ ‖B a‖ * ‖B' x - B' a‖ := norm_mul_le _ _
        _ ≤ cB * ‖B' x - B' a‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < cB * (ε / (3 * cB)) := mul_lt_mul_of_pos_left hB'_lt hcB
        _ = ε / 3 := by field_simp [hcB.ne']
    calc
      ‖F x - F a‖ ≤ ‖(A x - A a) + (B x - B a) * B' x‖ + ‖B a * (B' x - B' a)‖ := by
        rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖A x - A a‖ + ‖(B x - B a) * B' x‖ + ‖B a * (B' x - B' a)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hA_lt hterm₂) hterm₃
      _ = ε := by ring
  have hF_sub_gen : ∀ C₀ : Set E, F '' C₀ ⊆ A '' C₀ + B '' C₀ * B' '' C₀ := by
    intro C₀
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨A x, ⟨x, hx, rfl⟩, B x * B' x, ⟨B x, ⟨x, hx, rfl⟩, B' x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  have hF_pbdd : IsPartiallyBoundedOn F univ := fun C₀ _ hC₀ ↦
    (isBounded_add_of_isBounded (hA_pbdd C₀ (subset_univ _) hC₀)
      (isBounded_mul_of_isBounded (hB_pbdd C₀ (subset_univ _) hC₀)
        (hB'_bdd.subset (image_mono (subset_univ _))))).subset (hF_sub_gen C₀)
  have hF_setcon : IsPartiallyDSetContractionOn ψ F univ := by
    refine ⟨⟨hψ, hF_mono.monotoneOn univ, fun C₀ _ hC₀ hC₀_bdd ↦
      ⟨hF_pbdd C₀ (subset_univ _) hC₀, ?_⟩⟩, hcontr⟩
    rcases C₀.eq_empty_or_nonempty with rfl | hC₀_ne
    · simp [kuratowskiMeasure_empty, hψ.map_zero]
    have hAC₀_bdd : IsBounded (A '' C₀) := hA_pbdd C₀ (subset_univ _) hC₀
    have hBC₀_bdd : IsBounded (B '' C₀) := hB_pbdd C₀ (subset_univ _) hC₀
    have hB'C₀_bdd : IsBounded (B' '' C₀) := hB'_bdd.subset (image_mono (subset_univ _))
    have hB'C₀_alpha : kuratowskiMeasure (B' '' C₀) = 0 :=
      (kuratowskiMeasure_eq_zero_iff_isCompact_closure hB'C₀_bdd).2
        (hB'_pcomp C₀ (subset_univ _) hC₀)
    have hBC₀_alpha : kuratowskiMeasure (B '' C₀) ≤ ψ_B (kuratowskiMeasure C₀) :=
      kuratowskiMeasure_image_le_of_isPartiallyDLipschitzOn hB_lip (subset_univ _) hC₀ hC₀_bdd
    have hAC₀_alpha : kuratowskiMeasure (A '' C₀) ≤ ψ_A (kuratowskiMeasure C₀) :=
      kuratowskiMeasure_image_le_of_isPartiallyDLipschitzOn hA_lip (subset_univ _) hC₀ hC₀_bdd
    have hprod_bdd : IsBounded (B '' C₀ * B' '' C₀) :=
      isBounded_mul_of_isBounded hBC₀_bdd hB'C₀_bdd
    have hM_le : setNorm (B' '' C₀) ≤ M :=
      setNorm_mono (hC₀_ne.image B') hB'_bdd (image_mono (subset_univ _))
    calc
      kuratowskiMeasure (F '' C₀)
          ≤ kuratowskiMeasure (A '' C₀ + B '' C₀ * B' '' C₀) :=
        kuratowskiMeasure_mono (hF_sub_gen C₀) (isBounded_add_of_isBounded hAC₀_bdd hprod_bdd)
      _ ≤ kuratowskiMeasure (A '' C₀) + kuratowskiMeasure (B '' C₀ * B' '' C₀) :=
        kuratowskiMeasure_add_le hAC₀_bdd hprod_bdd
      _ ≤ kuratowskiMeasure (A '' C₀) +
            (setNorm (B' '' C₀) * kuratowskiMeasure (B '' C₀) +
              setNorm (B '' C₀) * kuratowskiMeasure (B' '' C₀)) :=
        add_le_add le_rfl (kuratowskiMeasure_mul_le hBC₀_bdd hB'C₀_bdd)
      _ = kuratowskiMeasure (A '' C₀) + setNorm (B' '' C₀) * kuratowskiMeasure (B '' C₀) := by
        rw [hB'C₀_alpha, mul_zero, add_zero]
      _ ≤ ψ_A (kuratowskiMeasure C₀) + M * ψ_B (kuratowskiMeasure C₀) :=
        add_le_add hAC₀_alpha (mul_le_mul hM_le hBC₀_alpha
          (kuratowskiMeasure_nonneg hBC₀_bdd) (setNorm_nonneg _))
      _ = ψ (kuratowskiMeasure C₀) := by dsimp [ψ]; ring
  obtain ⟨x₀, hx₀_ineq⟩ := hx₀
  obtain ⟨xStar, _, hxStarFix, _, _⟩ :=
    exists_fixedPoint_of_isPartiallyDSetContraction isClosed_univ
    hreg (hcompat.on univ) (mapsTo_univ F univ) (hF_mono.monotoneOn univ) hF_pcont hF_pbdd hF_setcon
    (mem_univ x₀) hx₀_ineq
  exact ⟨xStar, hxStarFix.symm⟩

omit [PosMulMono E] in
/-- Theorem 4.2 of `arXiv:2301.03336v1`:
let `S` be a closed and partially bounded subset of a partially ordered Banach algebra
`(E, ≤, ‖·‖)` with order-closed topology. Let `A, C : S → E` and `B, B', D : E → E` be
nondecreasing operators with `B'` positive such that:
1. `A, B, C` are partially nonlinear $\mathcal{D}$-Lipschitzian with $\mathcal{D}$-functions
   `ψ_A, ψ_B, ψ_C`;
2. `oneSubInv = (I - D)⁻¹` is a nondecreasing right inverse of `I - D` that is partially nonlinear
   $\mathcal{D}$-Lipschitzian with $\mathcal{D}$-function `ψ_φ` and satisfies
   `(oneSubInv ∘ C)(S) ⊆ S`;
3. `B'` is partially continuous and `C` is partially compact on `S`, and `T' = B' ∘ oneSubInv ∘ C`
   is bounded on `S`;
4. `A x + T x * T' y ∈ S` for all `x, y ∈ S`, where `T = B ∘ oneSubInv ∘ C`;
5. `quotInv = ((I - A) / T)⁻¹` maps `T'(S)` into `S`, is nondecreasing on `T'(S)`, and for each
   `z ∈ T'(S)`, `quotInv z ∈ S` is the unique solution in `S` of `A x + T x * z = x`;
6. there exists `x₀ ∈ S` with `x₀ ≤ A x₀ + T x₀ * T' x₀` or `A x₀ + T x₀ * T' x₀ ≤ x₀`.
If `‖T'(S)‖ * ψ_B (ψ_φ (ψ_C r)) + ψ_A r < r` for all `r > 0`, then the $2 \times 2$ block operator
matrix $\begin{pmatrix} A & B \cdot B' \\ C & D \end{pmatrix}$ has a fixed point
`(x^*, y^*) ∈ S × S`. -/
theorem exists_fixedPoint_blockMatrix_of_inverse {A B B' C D oneSubInv quotInv : E → E}
    {S : Set E} {ψ_A ψ_B ψ_C ψ_φ : ℝ → ℝ}
    (hclosed : IsClosed S) (hpbddS : IsPartiallyBoundedSet S)
    (hB'_pos : IsPositiveOperatorOn B' univ)
    (hA_mono : MonotoneOn A S) (hB_mono : Monotone B) (hB'_mono : Monotone B')
    (hC_mono : MonotoneOn C S)
    (hA_lip : IsPartiallyDLipschitzOn ψ_A A S) (hB_lip : IsPartiallyDLipschitzOn ψ_B B univ)
    (hC_lip : IsPartiallyDLipschitzOn ψ_C C S)
    (hinv_right : ∀ z : E, oneSubInv z - D (oneSubInv z) = z)
    (hinv_mono : Monotone oneSubInv)
    (hinv_lip : IsPartiallyDLipschitzOn ψ_φ oneSubInv univ)
    (hinvC_maps : MapsTo (oneSubInv ∘ C) S S)
    (hB'_pcont : IsPartiallyContinuousOn B' univ) (hC_pcomp : IsPartiallyCompactOn C S)
    (hT'_bdd : IsBounded ((B' ∘ oneSubInv ∘ C) '' S))
    (hclosed_op : ∀ x ∈ S, ∀ y ∈ S,
      A x + (B ∘ oneSubInv ∘ C) x * (B' ∘ oneSubInv ∘ C) y ∈ S)
    (hquot_maps : MapsTo quotInv ((B' ∘ oneSubInv ∘ C) '' S) S)
    (hquot_mono : MonotoneOn quotInv ((B' ∘ oneSubInv ∘ C) '' S))
    (hquot_sol : ∀ z ∈ (B' ∘ oneSubInv ∘ C) '' S,
      A (quotInv z) + (B ∘ oneSubInv ∘ C) (quotInv z) * z = quotInv z)
    (hquot_uniq : ∀ z ∈ (B' ∘ oneSubInv ∘ C) '' S, ∀ x ∈ S,
      A x + (B ∘ oneSubInv ∘ C) x * z = x → x = quotInv z)
    (hx₀ : ∃ x₀ ∈ S,
      x₀ ≤ A x₀ + (B ∘ oneSubInv ∘ C) x₀ * (B' ∘ oneSubInv ∘ C) x₀ ∨
        A x₀ + (B ∘ oneSubInv ∘ C) x₀ * (B' ∘ oneSubInv ∘ C) x₀ ≤ x₀)
    (hcontr : ∀ r > 0,
      setNorm ((B' ∘ oneSubInv ∘ C) '' S) * ψ_B (ψ_φ (ψ_C r)) + ψ_A r < r) :
    ∃ p : E × E, p.1 ∈ S ∧ p.2 ∈ S ∧ IsBlockMatrixFixedPt A B B' C D p := by
  let W : E → E := oneSubInv ∘ C
  let T : E → E := B ∘ W
  let T' : E → E := B' ∘ W
  have hT'_pos : IsPositiveOperatorOn T' S := fun x _ ↦ hB'_pos (mem_univ (W x))
  have hW_mono : MonotoneOn W S := fun x₁ hx₁ x₂ hx₂ hle ↦
    hinv_mono (hC_mono hx₁ hx₂ hle)
  have hT_mono : MonotoneOn T S := fun x₁ hx₁ x₂ hx₂ hle ↦
    hB_mono (hW_mono hx₁ hx₂ hle)
  have hT'_mono : MonotoneOn T' S := fun x₁ hx₁ x₂ hx₂ hle ↦
    hB'_mono (hW_mono hx₁ hx₂ hle)
  have hW_lip : IsPartiallyDLipschitzOn (ψ_φ ∘ ψ_C) W S := by
    refine ⟨hinv_lip.1.comp hC_lip.1, fun x hx y hy hcomp ↦ ?_⟩
    have hC_comp : AreComparable (C x) (C y) := by
      rcases hcomp with hle | hge
      · exact Or.inl (hC_mono hx hy hle)
      · exact Or.inr (hC_mono hy hx hge)
    calc
      ‖W x - W y‖ ≤ ψ_φ ‖C x - C y‖ := hinv_lip.2 (C x) (mem_univ _) (C y) (mem_univ _) hC_comp
      _ ≤ ψ_φ (ψ_C ‖x - y‖) :=
        hinv_lip.1.monotoneOn (norm_nonneg _) (hC_lip.1.nonneg (norm_nonneg _))
          (hC_lip.2 x hx y hy hcomp)
  have hT_lip : IsPartiallyDLipschitzOn (ψ_B ∘ ψ_φ ∘ ψ_C) T S := by
    refine ⟨hB_lip.1.comp hW_lip.1, fun x hx y hy hcomp ↦ ?_⟩
    have hW_comp : AreComparable (W x) (W y) := by
      rcases hcomp with hle | hge
      · exact Or.inl (hW_mono hx hy hle)
      · exact Or.inr (hW_mono hy hx hge)
    calc
      ‖T x - T y‖ ≤ ψ_B ‖W x - W y‖ := hB_lip.2 (W x) (mem_univ _) (W y) (mem_univ _) hW_comp
      _ ≤ ψ_B ((ψ_φ ∘ ψ_C) ‖x - y‖) :=
        hB_lip.1.monotoneOn (norm_nonneg _) (hW_lip.1.nonneg (norm_nonneg _))
          (hW_lip.2 x hx y hy hcomp)
  have hT'_pcc : IsPartiallyCompletelyContinuousOn T' S := by
    refine ⟨fun a ha ε hε ↦ ?_, fun C₀ hC₀S hC₀ hC₀_bdd ↦ ?_⟩
    · have hright_W : Tendsto (ψ_φ ∘ ψ_C) (nhdsWithin 0 (Ici 0)) (nhds 0) := by
        simpa only [hW_lip.1.map_zero] using hW_lip.1.tendsto_nhdsWithin_Ici le_rfl
      obtain ⟨δ_B', hδ_B', hB'_ball⟩ := hB'_pcont (W a) (mem_univ _) ε hε
      have hevW : ∀ᶠ r in nhdsWithin 0 (Ici 0), (ψ_φ ∘ ψ_C) r < δ_B' :=
        (tendsto_order.1 hright_W).2 δ_B' hδ_B'
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hevW
      obtain ⟨δ, hδ, hball⟩ := hevW
      refine ⟨δ, hδ, fun x hx hcomp hxa ↦ ?_⟩
      have hdist0 : dist ‖x - a‖ 0 < δ := by
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hW_comp : AreComparable (W x) (W a) := by
        rcases hcomp with hle | hge
        · exact Or.inl (hW_mono hx ha hle)
        · exact Or.inr (hW_mono ha hx hge)
      have hW_lt : ‖W x - W a‖ < δ_B' :=
        (hW_lip.2 x hx a ha hcomp).trans_lt (hball hdist0 (mem_Ici.2 (norm_nonneg _)))
      exact hB'_ball (W x) (mem_univ _) hW_comp hW_lt
    · have hCC₀_bdd : IsBounded (C '' C₀) := (hC_pcomp C₀ hC₀S hC₀).isBounded.subset subset_closure
      have hCC₀_chain : IsChain (· ≤ ·) (C '' C₀) :=
        isChain_image_of_monotoneOn hC_mono hC₀S hC₀
      have hCC₀_alpha : kuratowskiMeasure (C '' C₀) = 0 :=
        (kuratowskiMeasure_eq_zero_iff_isCompact_closure hCC₀_bdd).2
          (hC_pcomp C₀ hC₀S hC₀)
      have hWC₀_chain : IsChain (· ≤ ·) (W '' C₀) :=
        isChain_image_of_monotoneOn hW_mono hC₀S hC₀
      have hWC₀_bdd : IsBounded (W '' C₀) := by
        rcases C₀.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀C⟩
        · simp
        · obtain ⟨R₀, hR₀⟩ := hC₀_bdd.subset_closedBall x₀
          rw [Metric.isBounded_iff_subset_closedBall (W x₀)]
          refine ⟨(ψ_φ ∘ ψ_C) R₀, ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          rw [mem_closedBall, dist_eq_norm]
          have hxR : ‖x - x₀‖ ≤ R₀ := by simpa [dist_eq_norm] using hR₀ hx
          have hR0_nn : 0 ≤ R₀ := (norm_nonneg _).trans hxR
          exact (hW_lip.2 x (hC₀S hx) x₀ (hC₀S hx₀C)
            (isChain_areComparable hC₀ hx hx₀C)).trans
            (hW_lip.1.monotoneOn (norm_nonneg _) hR0_nn hxR)
      have hWC₀_alpha : kuratowskiMeasure (W '' C₀) = 0 := by
        refine le_antisymm ?_ (kuratowskiMeasure_nonneg hWC₀_bdd)
        have hW_eq : W '' C₀ = oneSubInv '' (C '' C₀) := image_comp oneSubInv C C₀
        rw [hW_eq]
        calc
          kuratowskiMeasure (oneSubInv '' (C '' C₀)) ≤ ψ_φ (kuratowskiMeasure (C '' C₀)) :=
            kuratowskiMeasure_image_le_of_isPartiallyDLipschitzOn hinv_lip (subset_univ _)
              hCC₀_chain hCC₀_bdd
          _ = 0 := by rw [hCC₀_alpha, hinv_lip.1.map_zero]
      exact isCompact_closure_comp_image_of_kuratowskiMeasure_eq_zero
        OrderClosedTopology.isOrderRegular hB'_pcont hWC₀_chain hWC₀_bdd hWC₀_alpha
  have hclosed_op' : ∀ x ∈ S, ∀ y ∈ S, T x * T' y + A x ∈ S := fun x hx y hy ↦ by
    rw [add_comm]
    exact hclosed_op x hx y hy
  have hquot_sol' : ∀ z ∈ T' '' S, T (quotInv z) * z + A (quotInv z) = quotInv z := fun z hz ↦ by
    rw [add_comm]
    exact hquot_sol z hz
  have hquot_uniq' : ∀ z ∈ T' '' S, ∀ x ∈ S, T x * z + A x = x → x = quotInv z :=
    fun z hz x hx heq ↦ hquot_uniq z hz x hx (by rw [add_comm]; exact heq)
  have hx₀' : ∃ x₀ ∈ S, x₀ ≤ T x₀ * T' x₀ + A x₀ ∨ T x₀ * T' x₀ + A x₀ ≤ x₀ := by
    obtain ⟨x₀, hx₀S, hle | hge⟩ := hx₀
    · exact ⟨x₀, hx₀S, Or.inl (by rw [add_comm]; exact hle)⟩
    · exact ⟨x₀, hx₀S, Or.inr (by rw [add_comm]; exact hge)⟩
  obtain ⟨xStar, hxStarS, hxStarFix⟩ := exists_fixedPoint_mul_add_of_inverse_of_orderClosed
    hclosed hpbddS hT'_pos hT_mono hT'_mono hA_mono hT_lip hA_lip
    hT'_pcc hT'_bdd hquot_maps hquot_mono hquot_sol' hquot_uniq' hx₀' hclosed_op' hcontr
  refine ⟨(xStar, W xStar), hxStarS, hinvC_maps hxStarS, ?_, ?_⟩
  · rw [add_comm]
    exact hxStarFix
  · exact sub_eq_iff_eq_add.1 (hinv_right (C xStar))

omit [PosMulMono E] in
/-- Corollary 4.3 of `arXiv:2301.03336v1`:
specialization of Theorem 4.2 when `D` is a nondecreasing contraction with
constant `k < 1` (so `(I - D)⁻¹` is automatically monotone under `OrderClosedTopology`),
`(I - D)⁻¹ ∘ C` maps `S` into `S`, and there exists `x₀ ∈ S` comparable with
`A x₀ + (B ∘ (I - D)⁻¹ ∘ C) x₀ * (B' ∘ (I - D)⁻¹ ∘ C) x₀`. -/
theorem exists_fixedPoint_blockMatrix_of_inverse_contraction {k : ℝ≥0}
    {A B B' C D quotInv : E → E} {S : Set E} {ψ_A ψ_B ψ_C : ℝ → ℝ}
    (hclosed : IsClosed S) (hpbddS : IsPartiallyBoundedSet S)
    (hB'_pos : IsPositiveOperatorOn B' univ)
    (hA_mono : MonotoneOn A S) (hB_mono : Monotone B) (hB'_mono : Monotone B')
    (hC_mono : MonotoneOn C S)
    (hA_lip : IsPartiallyDLipschitzOn ψ_A A S) (hB_lip : IsPartiallyDLipschitzOn ψ_B B univ)
    (hC_lip : IsPartiallyDLipschitzOn ψ_C C S)
    (hD_con : ContractingWith k D) (hD_mono : Monotone D)
    (hinvC_maps : MapsTo (oneSubInvOfContracting hD_con ∘ C) S S)
    (hB'_pcont : IsPartiallyContinuousOn B' univ) (hC_pcomp : IsPartiallyCompactOn C S)
    (hT'_bdd : IsBounded ((B' ∘ oneSubInvOfContracting hD_con ∘ C) '' S))
    (hclosed_op : ∀ x ∈ S, ∀ y ∈ S,
      A x + (B ∘ oneSubInvOfContracting hD_con ∘ C) x *
        (B' ∘ oneSubInvOfContracting hD_con ∘ C) y ∈ S)
    (hquot_maps : MapsTo quotInv ((B' ∘ oneSubInvOfContracting hD_con ∘ C) '' S) S)
    (hquot_mono : MonotoneOn quotInv ((B' ∘ oneSubInvOfContracting hD_con ∘ C) '' S))
    (hquot_sol : ∀ z ∈ (B' ∘ oneSubInvOfContracting hD_con ∘ C) '' S,
      A (quotInv z) + (B ∘ oneSubInvOfContracting hD_con ∘ C) (quotInv z) * z = quotInv z)
    (hquot_uniq : ∀ z ∈ (B' ∘ oneSubInvOfContracting hD_con ∘ C) '' S, ∀ x ∈ S,
      A x + (B ∘ oneSubInvOfContracting hD_con ∘ C) x * z = x → x = quotInv z)
    (hx₀ : ∃ x₀ ∈ S,
      x₀ ≤ A x₀ + (B ∘ oneSubInvOfContracting hD_con ∘ C) x₀ *
        (B' ∘ oneSubInvOfContracting hD_con ∘ C) x₀ ∨
      A x₀ + (B ∘ oneSubInvOfContracting hD_con ∘ C) x₀ *
        (B' ∘ oneSubInvOfContracting hD_con ∘ C) x₀ ≤ x₀)
    (hcontr : ∀ r > 0,
      setNorm ((B' ∘ oneSubInvOfContracting hD_con ∘ C) '' S) *
        ψ_B ((1 - (k : ℝ))⁻¹ * ψ_C r) + ψ_A r < r) :
    ∃ p : E × E, p.1 ∈ S ∧ p.2 ∈ S ∧ IsBlockMatrixFixedPt A B B' C D p :=
  exists_fixedPoint_blockMatrix_of_inverse hclosed hpbddS hB'_pos
    hA_mono hB_mono hB'_mono hC_mono hA_lip hB_lip hC_lip
    (oneSubInvOfContracting_spec hD_con)
    (monotone_oneSubInvOfContracting OrderClosedTopology.isOrderRegular hD_mono hD_con)
    (isPartiallyDLipschitz_oneSubInv hD_con (oneSubInvOfContracting_spec hD_con))
    hinvC_maps hB'_pcont hC_pcomp hT'_bdd hclosed_op hquot_maps hquot_mono
    hquot_sol hquot_uniq hx₀ hcontr

omit [PosMulMono E] in
/-- Corollary 4.4 of `arXiv:2301.03336v1`:
variant of Corollary 4.3 where `D` is a nondecreasing contraction (so `(I - D)⁻¹`
is automatically monotone under `OrderClosedTopology`), `(I - D)⁻¹(C(S)) ⊆ E` (without assuming
`C(S) ⊆ (I - D)(S)` or partial compactness of `C`), `B'` is partially completely continuous on `E`,
and there exists `x₀ ∈ S` comparable with
`A x₀ + (B ∘ (I - D)⁻¹ ∘ C) x₀ * (B' ∘ (I - D)⁻¹ ∘ C) x₀`, yielding a fixed point
`(x^*, y^*) ∈ S × E`. -/
theorem exists_fixedPoint_blockMatrix_of_inverse_contraction_prod {k : ℝ≥0}
    {A B B' C D quotInv : E → E} {S : Set E} {ψ_A ψ_B ψ_C : ℝ → ℝ}
    (hclosed : IsClosed S) (hpbddS : IsPartiallyBoundedSet S)
    (hB'_pos : IsPositiveOperatorOn B' univ)
    (hA_mono : MonotoneOn A S) (hB_mono : Monotone B) (hB'_mono : Monotone B')
    (hC_mono : MonotoneOn C S)
    (hA_lip : IsPartiallyDLipschitzOn ψ_A A S) (hB_lip : IsPartiallyDLipschitzOn ψ_B B univ)
    (hC_lip : IsPartiallyDLipschitzOn ψ_C C S)
    (hD_con : ContractingWith k D) (hD_mono : Monotone D)
    (hB'_pcc : IsPartiallyCompletelyContinuousOn B' univ)
    (hT'_bdd : IsBounded ((B' ∘ oneSubInvOfContracting hD_con ∘ C) '' S))
    (hclosed_op : ∀ x ∈ S, ∀ y ∈ S,
      A x + (B ∘ oneSubInvOfContracting hD_con ∘ C) x *
        (B' ∘ oneSubInvOfContracting hD_con ∘ C) y ∈ S)
    (hquot_maps : MapsTo quotInv ((B' ∘ oneSubInvOfContracting hD_con ∘ C) '' S) S)
    (hquot_mono : MonotoneOn quotInv ((B' ∘ oneSubInvOfContracting hD_con ∘ C) '' S))
    (hquot_sol : ∀ z ∈ (B' ∘ oneSubInvOfContracting hD_con ∘ C) '' S,
      A (quotInv z) + (B ∘ oneSubInvOfContracting hD_con ∘ C) (quotInv z) * z = quotInv z)
    (hquot_uniq : ∀ z ∈ (B' ∘ oneSubInvOfContracting hD_con ∘ C) '' S, ∀ x ∈ S,
      A x + (B ∘ oneSubInvOfContracting hD_con ∘ C) x * z = x → x = quotInv z)
    (hx₀ : ∃ x₀ ∈ S,
      x₀ ≤ A x₀ + (B ∘ oneSubInvOfContracting hD_con ∘ C) x₀ *
        (B' ∘ oneSubInvOfContracting hD_con ∘ C) x₀ ∨
      A x₀ + (B ∘ oneSubInvOfContracting hD_con ∘ C) x₀ *
        (B' ∘ oneSubInvOfContracting hD_con ∘ C) x₀ ≤ x₀)
    (hcontr : ∀ r > 0,
      setNorm ((B' ∘ oneSubInvOfContracting hD_con ∘ C) '' S) *
        ψ_B ((1 - (k : ℝ))⁻¹ * ψ_C r) + ψ_A r < r) :
    ∃ p : E × E, p.1 ∈ S ∧ IsBlockMatrixFixedPt A B B' C D p := by
  let oneSubInv := oneSubInvOfContracting hD_con
  have hinv_mono : Monotone oneSubInv :=
    monotone_oneSubInvOfContracting OrderClosedTopology.isOrderRegular hD_mono hD_con
  let W : E → E := oneSubInv ∘ C
  let T : E → E := B ∘ W
  let T' : E → E := B' ∘ W
  have hT'_pos : IsPositiveOperatorOn T' S := fun x _ ↦ hB'_pos (mem_univ (W x))
  have hW_mono : MonotoneOn W S := fun x₁ hx₁ x₂ hx₂ hle ↦ hinv_mono (hC_mono hx₁ hx₂ hle)
  have hT_mono : MonotoneOn T S := fun x₁ hx₁ x₂ hx₂ hle ↦ hB_mono (hW_mono hx₁ hx₂ hle)
  have hT'_mono : MonotoneOn T' S := fun x₁ hx₁ x₂ hx₂ hle ↦ hB'_mono (hW_mono hx₁ hx₂ hle)
  have hW_lip : IsPartiallyDLipschitzOn ((fun r ↦ (1 - (k : ℝ))⁻¹ * r) ∘ ψ_C) W S :=
    isPartiallyDLipschitz_oneSubInv_comp hD_con (oneSubInvOfContracting_spec hD_con) hC_lip
  have hT_lip : IsPartiallyDLipschitzOn
      (ψ_B ∘ (fun r ↦ (1 - (k : ℝ))⁻¹ * r) ∘ ψ_C) T S := by
    refine ⟨hB_lip.1.comp hW_lip.1, fun x hx y hy hcomp ↦ ?_⟩
    have hW_comp : AreComparable (W x) (W y) := by
      rcases hcomp with hle | hge
      · exact Or.inl (hW_mono hx hy hle)
      · exact Or.inr (hW_mono hy hx hge)
    calc
      ‖T x - T y‖ ≤ ψ_B ‖W x - W y‖ := hB_lip.2 (W x) (mem_univ _) (W y) (mem_univ _) hW_comp
      _ ≤ ψ_B (((fun r ↦ (1 - (k : ℝ))⁻¹ * r) ∘ ψ_C) ‖x - y‖) :=
        hB_lip.1.monotoneOn (norm_nonneg _) (hW_lip.1.nonneg (norm_nonneg _))
          (hW_lip.2 x hx y hy hcomp)
  have hT'_pcc : IsPartiallyCompletelyContinuousOn T' S := by
    refine ⟨fun a ha ε hε ↦ ?_, fun C₀ hC₀S hC₀ hC₀_bdd ↦ ?_⟩
    · have hright_W : Tendsto ((fun r ↦ (1 - (k : ℝ))⁻¹ * r) ∘ ψ_C)
          (nhdsWithin 0 (Ici 0)) (nhds 0) := by
        simpa only [hW_lip.1.map_zero] using hW_lip.1.tendsto_nhdsWithin_Ici le_rfl
      obtain ⟨δ_B', hδ_B', hB'_ball⟩ := hB'_pcc.1 (W a) (mem_univ _) ε hε
      have hevW : ∀ᶠ r in nhdsWithin 0 (Ici 0),
          ((fun r ↦ (1 - (k : ℝ))⁻¹ * r) ∘ ψ_C) r < δ_B' :=
        (tendsto_order.1 hright_W).2 δ_B' hδ_B'
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hevW
      obtain ⟨δ, hδ, hball⟩ := hevW
      refine ⟨δ, hδ, fun x hx hcomp hxa ↦ ?_⟩
      have hdist0 : dist ‖x - a‖ 0 < δ := by
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hW_comp : AreComparable (W x) (W a) := by
        rcases hcomp with hle | hge
        · exact Or.inl (hW_mono hx ha hle)
        · exact Or.inr (hW_mono ha hx hge)
      have hW_lt : ‖W x - W a‖ < δ_B' :=
        (hW_lip.2 x hx a ha hcomp).trans_lt (hball hdist0 (mem_Ici.2 (norm_nonneg _)))
      exact hB'_ball (W x) (mem_univ _) hW_comp hW_lt
    · have hWC₀_chain : IsChain (· ≤ ·) (W '' C₀) :=
        isChain_image_of_monotoneOn hW_mono hC₀S hC₀
      have hWC₀_bdd : IsBounded (W '' C₀) := by
        rcases C₀.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀C⟩
        · simp
        · obtain ⟨R₀, hR₀⟩ := hC₀_bdd.subset_closedBall x₀
          rw [Metric.isBounded_iff_subset_closedBall (W x₀)]
          refine ⟨((fun r ↦ (1 - (k : ℝ))⁻¹ * r) ∘ ψ_C) R₀, ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          rw [mem_closedBall, dist_eq_norm]
          have hxR : ‖x - x₀‖ ≤ R₀ := by simpa [dist_eq_norm] using hR₀ hx
          have hR0_nn : 0 ≤ R₀ := (norm_nonneg _).trans hxR
          exact (hW_lip.2 x (hC₀S hx) x₀ (hC₀S hx₀C)
            (isChain_areComparable hC₀ hx hx₀C)).trans
            (hW_lip.1.monotoneOn (norm_nonneg _) hR0_nn hxR)
      have hT'_eq : T' '' C₀ = B' '' (W '' C₀) := image_comp B' W C₀
      rw [hT'_eq]
      exact hB'_pcc.2 (W '' C₀) (subset_univ _) hWC₀_chain hWC₀_bdd
  have hclosed_op' : ∀ x ∈ S, ∀ y ∈ S, T x * T' y + A x ∈ S := fun x hx y hy ↦ by
    rw [add_comm]
    exact hclosed_op x hx y hy
  have hquot_sol' : ∀ z ∈ T' '' S, T (quotInv z) * z + A (quotInv z) = quotInv z := fun z hz ↦ by
    rw [add_comm]
    exact hquot_sol z hz
  have hquot_uniq' : ∀ z ∈ T' '' S, ∀ x ∈ S, T x * z + A x = x → x = quotInv z :=
    fun z hz x hx heq ↦ hquot_uniq z hz x hx (by rw [add_comm]; exact heq)
  have hx₀' : ∃ x₀ ∈ S, x₀ ≤ T x₀ * T' x₀ + A x₀ ∨ T x₀ * T' x₀ + A x₀ ≤ x₀ := by
    obtain ⟨x₀, hx₀S, hle | hge⟩ := hx₀
    · exact ⟨x₀, hx₀S, Or.inl (by rw [add_comm]; exact hle)⟩
    · exact ⟨x₀, hx₀S, Or.inr (by rw [add_comm]; exact hge)⟩
  obtain ⟨xStar, hxStarS, hxStarFix⟩ := exists_fixedPoint_mul_add_of_inverse_of_orderClosed
    hclosed hpbddS hT'_pos hT_mono hT'_mono hA_mono hT_lip hA_lip
    hT'_pcc hT'_bdd hquot_maps hquot_mono hquot_sol' hquot_uniq' hx₀' hclosed_op' hcontr
  refine ⟨(xStar, W xStar), hxStarS, ?_, ?_⟩
  · rw [add_comm]
    exact hxStarFix
  · exact sub_eq_iff_eq_add.1 (oneSubInvOfContracting_spec hD_con (C xStar))

end SectionFourCorollariesAndTheoremTwo

end Papers.arxiv_2301_03336
