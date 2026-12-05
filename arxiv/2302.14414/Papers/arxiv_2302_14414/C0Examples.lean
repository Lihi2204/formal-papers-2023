module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Ciaci, "On the transfinite
   symmetric strong diameter two property", arXiv:2302.14414, https://arxiv.org/abs/2302.14414v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14414.C0Spaces
public import PaperLib.MeasureTheory.Measure.MeasureAlgebra
public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Compactification.StoneCech

import Mathlib.Tactic.Choose

/-!
# Examples of $C_0(X)$, $C(K)$, Stone Spaces, and $L^\infty(\mu)$

This module formalizes the $C_0(X)$, compact $C(K)$, Stone space, and general $L^\infty(\mu)$
parts of Example 3.3 from Section 3 of Stefano Ciaci,
*On the transfinite symmetric strong diameter two property* (`arXiv:2302.14414`):

- `Papers.arxiv_2302_14414.separable_c0_not_hasTransfiniteSSD2P_aleph1`,
  `Papers.arxiv_2302_14414.c0_unitInterval_not_hasTransfiniteSSD2P_aleph1`,
  `Papers.arxiv_2302_14414.continuousMap_unitInterval_not_hasTransfiniteSSD2P_aleph1`:
  separable locally compact Hausdorff $C_0(X, \mathbb{R})$ spaces, $C_0([0, 1], \mathbb{R})$, and
  $C([0, 1], \mathbb{R})$ fail $\mathrm{SSD2P}_{\aleph_1}$
  (Example 3.3(i), and Section 1, line 137).
- `Papers.arxiv_2302_14414.stoneCech_remainder_nat_cellularity`,
  `Papers.arxiv_2302_14414.continuousMap_stoneCech_remainder_nat_hasTransfiniteASSD2P`,
  `Papers.arxiv_2302_14414.continuousMap_compact_stoneCech_remainder_nat_hasTransfiniteASSD2P`:
  the Stone–Čech remainder $\beta\mathbb{N} \setminus \mathbb{N}$ has cellularity $2^{\aleph_0}$,
  and both $C_0(\beta\mathbb{N} \setminus \mathbb{N}, \mathbb{R})$ and
  $C(\beta\mathbb{N} \setminus \mathbb{N}, \mathbb{R})$ enjoy
  $\mathrm{1\text{-}ASSD2P}_{2^{\aleph_0}}$ (Example 3.3(ii)).
- `Papers.arxiv_2302_14414.stoneSpectrum_cellularity_ge`,
  `Papers.arxiv_2302_14414.stoneSpectrum_c0_hasTransfiniteASSD2P`,
  `Papers.arxiv_2302_14414.lp_infty_measure_hasTransfiniteASSD2P`:
  cellularity lower bounds on Stone spaces and the sharp cellularity-based
  $\mathrm{1\text{-}ASSD2P}_{\mathrm{cell}(S(\mathfrak{B}_\mu))}$ results for
  $C_0(\mathrm{StoneSpectrum}(B), \mathbb{R})$ and $L^\infty(\mu)$ (Example 3.3(iii)).

## Source correspondence

- `main.tex`, `\label{section: C_0(X) spaces}` (lines 449–458) and
  Section 1 (line 137).

## Formalization notes

- Example 3.3(iii), paragraphs 2–3 (`main.tex`, lines 456–458, `arXiv:2302.14414v1`): the preprint
  states that for a regular positive Borel measure $\mu$ on a $T_4$ locally compact space,
  $L_\infty(\mu)$ enjoys $\mathrm{1\text{-}ASSD2P}_{\lvert\mathfrak{B}_\mu\rvert}$ whenever
  $\lvert\mathfrak{B}_\mu\rvert > \aleph_0$, and states $\lvert\mathfrak{B}_\mu\rvert = \kappa$
  for the counting measure on $\kappa > \aleph_0$. Theorem 3.1(ii) instead yields the cellularity
  bound $\mathrm{1\text{-}ASSD2P}_{\mathrm{cell}(S(\mathfrak{B}_\mu))}$. See
  `Papers/arxiv_2302_14414/README.md` (`## Formalization Notes`),
  `lp_infty_measure_hasTransfiniteASSD2P`, and
  `Papers.arxiv_2302_14414.example_lebesgue_unitInterval_not_hasTransfiniteASSD2P`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Cardinal ENNReal ZeroAtInfty

namespace Papers.arxiv_2302_14414

universe u

private def c0EquivContinuousMapCompact (K : Type u) [TopologicalSpace K] [CompactSpace K] :
    C₀(K, ℝ) ≃ₗᵢ[ℝ] C(K, ℝ) where
  toFun f := f.toContinuousMap
  invFun f :=
    { toContinuousMap := f
      zero_at_infty' := by
        rw [Filter.cocompact_eq_bot]
        exact Filter.tendsto_bot }
  left_inv f := by ext; rfl
  right_inv f := by ext; rfl
  map_add' f g := by ext; rfl
  map_smul' c f := by ext; rfl
  norm_map' f := rfl

private lemma exists_sphere_eval_ge_of_unit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : StrongDual ℝ E} (hf : ‖f‖ = 1) {r : ℝ} (hr : r < 1) :
    ∃ x ∈ Metric.sphere (0 : E) 1, r < f x := by
  let r' : ℝ := max r 0
  obtain ⟨w, hw⟩ :=
    f.exists_mul_lt_of_lt_opNorm (le_max_right r 0) (by rw [hf]; exact max_lt hr zero_lt_one)
  have hw_pos : 0 < ‖w‖ := by
    by_contra hle
    have hw0 : ‖w‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg w)
    rw [hw0, norm_eq_zero.mp hw0, map_zero, norm_zero, mul_zero] at hw
    exact lt_irrefl 0 hw
  let sgn : ℝ := if 0 ≤ f w then 1 else -1
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  refine ⟨(sgn * ‖w‖⁻¹) • w, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_mul, Real.norm_eq_abs, hsgn_abs, one_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  · have hmul : sgn * f w = |f w| := by
      dsimp [sgn]; split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
    have hfx : f ((sgn * ‖w‖⁻¹) • w) = |f w| * ‖w‖⁻¹ := by
      rw [map_smul, smul_eq_mul, mul_comm sgn ‖w‖⁻¹, mul_assoc, hmul, mul_comm]
    have hlt : r' < |f w| * ‖w‖⁻¹ := by
      rw [← Real.norm_eq_abs]
      exact (lt_mul_inv_iff₀ hw_pos).mpr hw
    exact (le_max_left r 0).trans_lt (hlt.trans_eq hfx.symm)

/-! ### Example 3.3: Separable $C_0(X)$, $C(\beta\mathbb{N} \setminus \mathbb{N})$,
    Stone spaces, and $L_\infty(\mu)$ -/

section Examples

/-- Example 3.3, `(i)`: for every separable
locally compact Hausdorff space $X$, $C_0(X, \mathbb{R})$ fails $\mathrm{SSD2P}_{\aleph_1}$. -/
theorem separable_c0_not_hasTransfiniteSSD2P_aleph1 {X : Type u} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [TopologicalSpace.SeparableSpace X] :
    ¬ HasTransfiniteSSD2P C₀(X, ℝ) ℵ₁ := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  have htd_le : TopologicalSpace.topologicalDensity X ≤ ℵ₀ :=
    (TopologicalSpace.topologicalDensity_le_card_of_dense hD_dense).trans
      (Cardinal.le_aleph0_iff_set_countable.mpr hD_count)
  have hdens_eq : densityChar X = ℵ₀ := Cardinal.add_eq_right le_rfl htd_le
  have hsucc : Order.succ (densityChar X) = ℵ₁ := by
    rw [hdens_eq, Cardinal.succ_aleph0]
  rw [← hsucc]
  exact c0_not_hasTransfiniteSSD2P_succ_density

/-- Example 3.3, `(i)` (see also
`main.tex`, line 137): $C_0([0, 1], \mathbb{R})$ fails $\mathrm{SSD2P}_{\aleph_1}$. -/
theorem c0_unitInterval_not_hasTransfiniteSSD2P_aleph1 :
    ¬ HasTransfiniteSSD2P C₀(Set.Icc (0 : ℝ) 1, ℝ) ℵ₁ :=
  separable_c0_not_hasTransfiniteSSD2P_aleph1

/-- Example 3.3, `(i)` (see also
`main.tex`, line 137): $C([0, 1], \mathbb{R})$ fails $\mathrm{SSD2P}_{\aleph_1}$. -/
theorem continuousMap_unitInterval_not_hasTransfiniteSSD2P_aleph1 :
    ¬ HasTransfiniteSSD2P C(Set.Icc (0 : ℝ) 1, ℝ) ℵ₁ := by
  rw [← LinearIsometryEquiv.hasTransfiniteSSD2P_iff
    (c0EquivContinuousMapCompact (Set.Icc (0 : ℝ) 1)) ℵ₁]
  exact c0_unitInterval_not_hasTransfiniteSSD2P_aleph1

private def binaryBranchSet (f : ℕ → Bool) : Set (List Bool) :=
  Set.range fun n : ℕ ↦ List.ofFn fun i : Fin n ↦ f i

private lemma infinite_binaryBranchSet (f : ℕ → Bool) : (binaryBranchSet f).Infinite := by
  refine Set.infinite_range_of_injective fun m n hmn ↦ ?_
  have hlen := congrArg List.length hmn
  simpa using hlen

private lemma finite_inter_binaryBranchSet {f g : ℕ → Bool} (hfg : f ≠ g) :
    (binaryBranchSet f ∩ binaryBranchSet g).Finite := by
  have hex : ∃ n : ℕ, f n ≠ g n := by
    by_contra hnone
    push Not at hnone
    exact hfg (funext hnone)
  obtain ⟨n₀, hn₀⟩ := hex
  refine ((Finset.range (n₀ + 1)).image
    (fun n : ℕ ↦ List.ofFn fun i : Fin n ↦ f i)).finite_toSet.subset ?_
  rintro l ⟨⟨m, rfl⟩, ⟨k, hk⟩⟩
  have hmk : m = k := by
    have hlen := congrArg List.length hk
    simpa using hlen.symm
  subst hmk
  simp only [Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
  refine ⟨m, ?_, rfl⟩
  by_contra hge
  push Not at hge
  have hlt : n₀ < m := Nat.lt_of_succ_le hge
  have hidx := congrArg (fun xs : List Bool ↦ xs[n₀]?) hk
  simp [hlt] at hidx
  exact hn₀ hidx.symm

/-- Example 3.3, `(ii)` (cellularity):
the Stone–Čech remainder $\beta\mathbb{N} \setminus \mathbb{N}$ has cellularity $2^{\aleph_0}$. -/
theorem stoneCech_remainder_nat_cellularity :
    let _ : TopologicalSpace (Ultrafilter ℕ) := Ultrafilter.topologicalSpace
    cellularityChar
      {u : Ultrafilter ℕ // u ∉ Set.range (pure : ℕ → Ultrafilter ℕ)} =
      (2 : Cardinal.{0}) ^ ℵ₀ := by
  classical
  let _ : TopologicalSpace (Ultrafilter ℕ) := Ultrafilter.topologicalSpace
  let XStar := {u : Ultrafilter ℕ // u ∉ Set.range (pure : ℕ → Ultrafilter ℕ)}
  have hupper : cellularityChar XStar ≤ (2 : Cardinal.{0}) ^ ℵ₀ := by
    have hcell_le : TopologicalSpace.cellularity XStar ≤ (2 : Cardinal.{0}) ^ ℵ₀ := by
      refine csSup_le (TopologicalSpace.nonempty_cellularity_set (X := XStar)) ?_
      rintro _ ⟨Cfam, hCfam, rfl⟩
      have hex_s : ∀ U : Cfam,
          ∃ s : Set ℕ, (∃ u : XStar, s ∈ u.1) ∧ ∀ u : XStar, s ∈ u.1 → u ∈ U.1 := by
        intro U
        obtain ⟨u₀, hu₀⟩ := (hCfam.1 U.1 U.2).2
        obtain ⟨W, hW_open, hU_eq⟩ := isOpen_induced_iff.mp (hCfam.1 U.1 U.2).1
        have hu₀W : u₀.1 ∈ W := by rwa [← hU_eq] at hu₀
        obtain ⟨_, ⟨s, rfl⟩, hsu₀, hsW⟩ :=
          ultrafilterBasis_is_basis.mem_nhds_iff.mp (hW_open.mem_nhds hu₀W)
        refine ⟨s, ⟨u₀, hsu₀⟩, fun u hsu ↦ ?_⟩
        rw [← hU_eq]
        exact hsW hsu
      choose s hs_ne hs_sub using hex_s
      have hinj : Function.Injective s := by
        intro U V hUV
        apply Subtype.ext
        by_contra hne
        obtain ⟨u, hsu⟩ := hs_ne U
        have hsuV : s V ∈ u.1 := hUV ▸ hsu
        exact Set.disjoint_left.mp (hCfam.2 U.2 V.2 hne) (hs_sub U u hsu) (hs_sub V u hsuV)
      calc #Cfam ≤ #(Set ℕ) := Cardinal.mk_le_of_injective hinj
        _ = (2 : Cardinal.{0}) ^ ℵ₀ := by simp
    exact Cardinal.add_le_of_le (Cardinal.cantor ℵ₀).le hcell_le (Cardinal.cantor ℵ₀).le
  have hlower : (2 : Cardinal.{0}) ^ ℵ₀ ≤ cellularityChar XStar := by
    let _ : Denumerable (List Bool) := Denumerable.ofEncodableOfInfinite (List Bool)
    let e : List Bool ≃ ℕ := Denumerable.eqv (List Bool)
    let A (f : ℕ → Bool) : Set ℕ := e '' binaryBranchSet f
    have hA_inf : ∀ f : ℕ → Bool, (A f).Infinite := fun f ↦
      (infinite_binaryBranchSet f).image e.injective.injOn
    have hA_disj : ∀ {f g : ℕ → Bool}, f ≠ g → (A f ∩ A g).Finite := fun hfg ↦ by
      rw [← Set.image_inter e.injective]
      exact (finite_inter_binaryBranchSet hfg).image e
    let Uof (f : ℕ → Bool) : Set XStar := {u : XStar | A f ∈ u.1}
    have hU_open : ∀ f : ℕ → Bool, IsOpen (Uof f) := fun f ↦
      (ultrafilter_isOpen_basic (A f)).preimage continuous_subtype_val
    have hU_ne : ∀ f : ℕ → Bool, (Uof f).Nonempty := by
      intro f
      have hnebot : (Filter.cofinite ⊓ Filter.principal (A f)).NeBot :=
        (hA_inf f).cofinite_inf_principal_neBot
      let u : Ultrafilter ℕ := @Ultrafilter.of _ _ hnebot
      have hu_le : (u : Filter ℕ) ≤ Filter.cofinite ⊓ Filter.principal (A f) :=
        Ultrafilter.of_le _
      have hu_free : u ∉ Set.range (pure : ℕ → Ultrafilter ℕ) := by
        rintro ⟨n, hn⟩
        have hn' : (pure n : Filter ℕ) = (u : Filter ℕ) := congrArg Ultrafilter.toFilter hn
        have hu_le' : (pure n : Filter ℕ) ≤ Filter.cofinite ⊓ Filter.principal (A f) := by
          rw [hn']
          exact hu_le
        have hmem_compl : ({n}ᶜ : Set ℕ) ∈ (pure n : Filter ℕ) :=
          hu_le' (Filter.mem_inf_of_left
            (Filter.mem_cofinite.mpr (by rw [compl_compl]; exact Set.finite_singleton n)))
        simp at hmem_compl
      refine ⟨⟨u, hu_free⟩, ?_⟩
      exact hu_le (Filter.mem_inf_of_right (Filter.mem_principal_self (A f)))
    have hU_disj : Pairwise (fun f g ↦ Disjoint (Uof f) (Uof g)) := by
      intro f g hfg
      rw [Set.disjoint_left]
      intro u huf hug
      have hinter : A f ∩ A g ∈ u.1 := Filter.inter_mem huf hug
      obtain ⟨n, _, hpure⟩ := Ultrafilter.eq_pure_of_finite_mem (hA_disj hfg) hinter
      exact u.2 ⟨n, hpure.symm⟩
    have hinj : Function.Injective Uof := by
      intro f g hfg
      by_contra hne
      obtain ⟨u, hu⟩ := hU_ne f
      have hug : u ∈ Uof g := hfg ▸ hu
      exact Set.disjoint_left.mp (hU_disj hne) hu hug
    have hfam : TopologicalSpace.IsCellularFamily (Set.range Uof) := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨f, rfl⟩; exact ⟨hU_open f, hU_ne f⟩
      · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ hne
        exact hU_disj fun hfg ↦ hne (congrArg Uof hfg)
    have hle_sup : #(Set.range Uof) ≤ TopologicalSpace.cellularity XStar :=
      le_csSup (TopologicalSpace.bddAbove_cellularity_set (X := XStar))
        ⟨Set.range Uof, hfam, rfl⟩
    calc (2 : Cardinal.{0}) ^ ℵ₀ = #(ℕ → Bool) := by simp
      _ = #(Set.range Uof) := by simpa using (Cardinal.mk_range_eq_of_injective hinj).symm
      _ ≤ TopologicalSpace.cellularity XStar := hle_sup
      _ ≤ cellularityChar XStar := le_self_add
  exact le_antisymm hupper hlower

/-- The Stone–Čech remainder $\beta\mathbb{N} \setminus \mathbb{N}$ is closed in
$\beta\mathbb{N}$ (hence compact). -/
theorem isClosed_stoneCech_remainder_nat :
    let _ : TopologicalSpace (Ultrafilter ℕ) := Ultrafilter.topologicalSpace
    IsClosed {u : Ultrafilter ℕ | u ∉ Set.range (pure : ℕ → Ultrafilter ℕ)} := by
  let _ : TopologicalSpace (Ultrafilter ℕ) := Ultrafilter.topologicalSpace
  rw [← isOpen_compl_iff]
  have hcompl : {u : Ultrafilter ℕ | u ∉ Set.range (pure : ℕ → Ultrafilter ℕ)}ᶜ =
      ⋃ n : ℕ, {u : Ultrafilter ℕ | ({n} : Set ℕ) ∈ u} := by
    ext u
    simp only [mem_compl_iff, mem_ofPred_eq, not_not, mem_range, mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, rfl⟩; exact ⟨n, by simp⟩
    · rintro ⟨n, hn⟩
      obtain ⟨m, hm, hpure⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_singleton n) hn
      rw [Set.mem_singleton_iff] at hm
      exact ⟨m, hpure.symm⟩
  rw [hcompl]
  exact isOpen_iUnion fun n ↦ ultrafilter_isOpen_basic {n}

/-- Example 3.3, `(ii)` ($\mathrm{1\text{-}ASSD2P}$):
$C_0(\beta\mathbb{N} \setminus \mathbb{N})$ enjoys $\mathrm{1\text{-}ASSD2P}_{2^{\aleph_0}}$. -/
theorem continuousMap_stoneCech_remainder_nat_hasTransfiniteASSD2P :
    let _ : TopologicalSpace (Ultrafilter ℕ) := Ultrafilter.topologicalSpace
    HasTransfiniteASSD2P
      C₀({u : Ultrafilter ℕ // u ∉ Set.range (pure : ℕ → Ultrafilter ℕ)}, ℝ)
      ((2 : Cardinal.{0}) ^ ℵ₀) := by
  let _ : TopologicalSpace (Ultrafilter ℕ) := Ultrafilter.topologicalSpace
  let XStar := {u : Ultrafilter ℕ // u ∉ Set.range (pure : ℕ → Ultrafilter ℕ)}
  have _ : CompactSpace XStar :=
    isCompact_iff_compactSpace.mp isClosed_stoneCech_remainder_nat.isCompact
  have hcell : ℵ₀ < cellularityChar XStar := by
    rw [stoneCech_remainder_nat_cellularity]
    exact Cardinal.cantor ℵ₀
  have h := c0_hasTransfiniteASSD2P_cellularity (X := XStar) hcell
  rwa [stoneCech_remainder_nat_cellularity] at h

/-- Example 3.3, `(ii)` ($\mathrm{1\text{-}ASSD2P}$):
$C(\beta\mathbb{N} \setminus \mathbb{N})$ enjoys $\mathrm{1\text{-}ASSD2P}_{2^{\aleph_0}}$. -/
theorem continuousMap_compact_stoneCech_remainder_nat_hasTransfiniteASSD2P :
    let _ : TopologicalSpace (Ultrafilter ℕ) := Ultrafilter.topologicalSpace
    have _ : CompactSpace
        {u : Ultrafilter ℕ // u ∉ Set.range (pure : ℕ → Ultrafilter ℕ)} :=
      isCompact_iff_compactSpace.mp isClosed_stoneCech_remainder_nat.isCompact
    HasTransfiniteASSD2P
      C({u : Ultrafilter ℕ // u ∉ Set.range (pure : ℕ → Ultrafilter ℕ)}, ℝ)
      ((2 : Cardinal.{0}) ^ ℵ₀) := by
  let _ : TopologicalSpace (Ultrafilter ℕ) := Ultrafilter.topologicalSpace
  dsimp only
  have _ : CompactSpace
      {u : Ultrafilter ℕ // u ∉ Set.range (pure : ℕ → Ultrafilter ℕ)} :=
    isCompact_iff_compactSpace.mp isClosed_stoneCech_remainder_nat.isCompact
  rw [← LinearIsometryEquiv.hasTransfiniteASSD2P_iff
    (c0EquivContinuousMapCompact
      {u : Ultrafilter ℕ // u ∉ Set.range (pure : ℕ → Ultrafilter ℕ)})
    ((2 : Cardinal.{0}) ^ ℵ₀)]
  exact continuousMap_stoneCech_remainder_nat_hasTransfiniteASSD2P

/-- Example 3.3, `(iii)` (Stone spaces):
any pairwise disjoint family of nonzero elements in a Boolean algebra `B` induces a cellular
family of basic clopens of the same cardinality in `StoneSpectrum B`. -/
theorem stoneSpectrum_cellularity_ge {B : Type u} [BooleanAlgebra B] {I : Type u}
    (b : I → B) (hb_ne : ∀ i : I, b i ≠ ⊥)
    (hb_disj : Pairwise (fun i j ↦ Disjoint (b i) (b j))) :
    #I ≤ cellularityChar (StoneSpectrum B) := by
  classical
  have hbasic_ne : ∀ i : I, (StoneSpectrum.basicSet (b i)).Nonempty := by
    intro i
    obtain ⟨P, hP_prime, hbP, _⟩ :=
      Order.PFilter.exists_isPrime_mem_notMem_of_not_le fun hle ↦ hb_ne i (le_bot_iff.mp hle)
    exact ⟨⟨P, hP_prime⟩, hbP⟩
  have hbasic_disj :
      Pairwise fun i j ↦
        Disjoint (StoneSpectrum.basicSet (b i)) (StoneSpectrum.basicSet (b j)) := by
    intro i j hij
    rw [Set.disjoint_iff_inter_eq_empty, ← StoneSpectrum.basicSet_inf,
      disjoint_iff.mp (hb_disj hij), StoneSpectrum.basicSet_bot]
  have hinj : Function.Injective (fun i : I ↦ StoneSpectrum.basicSet (b i)) := by
    intro i j hij
    by_contra hne
    obtain ⟨U, hU⟩ := hbasic_ne i
    have heq : StoneSpectrum.basicSet (b i) = StoneSpectrum.basicSet (b j) := hij
    have hUj : U ∈ StoneSpectrum.basicSet (b j) := heq ▸ hU
    exact Set.disjoint_left.mp (hbasic_disj hne) hU hUj
  have hfam : TopologicalSpace.IsCellularFamily
      (Set.range fun i : I ↦ StoneSpectrum.basicSet (b i)) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨StoneSpectrum.isOpen_basicSet (b i), hbasic_ne i⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      exact hbasic_disj fun hij ↦ hne (congrArg (fun k ↦ StoneSpectrum.basicSet (b k)) hij)
  calc #I = #(Set.range fun i : I ↦ StoneSpectrum.basicSet (b i)) := by
        simpa using (Cardinal.mk_range_eq_of_injective hinj).symm
    _ ≤ TopologicalSpace.cellularity (StoneSpectrum B) :=
        le_csSup (TopologicalSpace.bddAbove_cellularity_set (X := StoneSpectrum B)) ⟨_, hfam, rfl⟩
    _ ≤ cellularityChar (StoneSpectrum B) := le_self_add

/-- Sharp cellularity-based replacement for Example 3.3, `(iii)`, paragraph 2 (Stone space
case): for any
Boolean algebra `B` whose Stone spectrum satisfies `ℵ₀ < cellularityChar (StoneSpectrum B)`,
$C_0(\mathrm{StoneSpectrum}(B), \mathbb{R})$ enjoys
$\mathrm{1\text{-}ASSD2P}_{\mathrm{cell}(\mathrm{StoneSpectrum}(B))}$. -/
theorem stoneSpectrum_c0_hasTransfiniteASSD2P {B : Type u} [BooleanAlgebra B]
    (hcell : ℵ₀ < cellularityChar (StoneSpectrum B)) :
    HasTransfiniteASSD2P C₀(StoneSpectrum B, ℝ) (cellularityChar (StoneSpectrum B)) :=
  c0_hasTransfiniteASSD2P_cellularity hcell

private lemma ae_abs_le_norm_of_Lp_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℝ ⊤ μ) : ∀ᵐ x ∂μ, |(f : X → ℝ) x| ≤ ‖f‖ := by
  refine (ae_le_eLpNormEssSup (f := (f : X → ℝ)) (μ := μ)).mono fun x hx ↦ ?_
  rw [Lp.norm_def, ← Real.norm_eq_abs]
  have h1 : (‖(f : X → ℝ) x‖₊ : ℝ≥0∞) ≤ eLpNorm (f : X → ℝ) ⊤ μ := by
    rw [eLpNorm_exponent_top]
    · exact hx
    · exact (Lp.stronglyMeasurable f).aestronglyMeasurable
  have h2 := ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne h1
  simpa using h2

private lemma lp_top_norm_le_of_ae_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {C : ℝ} (hC : 0 ≤ C) {f : Lp ℝ ⊤ μ} (hf : ∀ᵐ x ∂μ, |(f : X → ℝ) x| ≤ C) :
    ‖f‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.stronglyMeasurable f).aestronglyMeasurable]
  have hle : eLpNormEssSup (f : X → ℝ) μ ≤ ENNReal.ofReal C := by
    refine eLpNormEssSup_le_of_ae_bound (hf.mono fun x hx ↦ ?_)
    simpa [Real.norm_eq_abs] using hx
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hC)

/-- Sharp cellularity-based replacement for Example 3.3, `(iii)`, paragraph 2: for any measure $\mu$
whose measure algebra $\mathfrak{B}_\mu$ has Stone spectrum with
$\mathrm{cell}(S(\mathfrak{B}_\mu)) > \aleph_0$, the real Banach space $L^\infty(\mu)$ enjoys
$\mathrm{1\text{-}ASSD2P}_{\mathrm{cell}(S(\mathfrak{B}_\mu))}$. -/
theorem lp_infty_measure_hasTransfiniteASSD2P {X : Type u} [MeasurableSpace X]
    (μ : Measure X)
    (hcell : ℵ₀ < cellularityChar (StoneSpectrum (MeasureAlgebra μ))) :
    HasTransfiniteASSD2P (Lp ℝ ⊤ μ)
      (cellularityChar (StoneSpectrum (MeasureAlgebra μ))) := by
  classical
  let B := MeasureAlgebra μ
  let S := StoneSpectrum B
  let κ : Cardinal.{u} := cellularityChar S
  have hcell_eq : TopologicalSpace.cellularity S = κ := by
    by_cases hle : TopologicalSpace.cellularity S ≤ ℵ₀
    · have heq : κ = ℵ₀ := Cardinal.add_eq_right le_rfl hle
      have hcell' : ℵ₀ < κ := hcell
      rw [heq] at hcell'
      exact absurd hcell' (lt_irrefl _)
    · push Not at hle
      exact le_antisymm le_self_add (Cardinal.add_le_of_le hle.le le_rfl hle.le)
  intro A hA_sph hA_card
  let κ₀ : Cardinal.{u} := max #A ℵ₀
  have hκ₀_lt : κ₀ < TopologicalSpace.cellularity S := by
    rw [hcell_eq]
    exact max_lt hA_card hcell
  obtain ⟨_, ⟨Cfam, hCfam, rfl⟩, hCfam_gt⟩ :=
    (lt_csSup_iff (TopologicalSpace.bddAbove_cellularity_set (X := S))
      (TopologicalSpace.nonempty_cellularity_set (X := S))).mp hκ₀_lt
  have hex_b : ∀ U : Cfam, ∃ b : B, b ≠ ⊥ ∧ StoneSpectrum.basicSet b ⊆ U.1 := by
    intro U
    obtain ⟨p, hpU⟩ := (hCfam.1 U.1 U.2).2
    obtain ⟨_, ⟨b, rfl⟩, hpb, hbU⟩ :=
      StoneSpectrum.isTopologicalBasis_range_basicSet.isOpen_iff.mp
        (hCfam.1 U.1 U.2).1 p hpU
    refine ⟨b, ?_, hbU⟩
    intro hbot
    rw [hbot, StoneSpectrum.basicSet_bot] at hpb
    exact hpb
  choose b hb_ne hb_sub using hex_b
  have hb_disj : Pairwise fun U V : Cfam ↦ Disjoint (b U) (b V) := by
    intro U V hUV
    have hdisj_U : Disjoint U.1 V.1 := hCfam.2 U.2 V.2 (Subtype.coe_ne_coe.mpr hUV)
    have hdisj_b : Disjoint (StoneSpectrum.basicSet (b U)) (StoneSpectrum.basicSet (b V)) :=
      hdisj_U.mono (hb_sub U) (hb_sub V)
    rw [disjoint_iff]
    apply StoneSpectrum.basicSet_injective
    rw [StoneSpectrum.basicSet_inf, StoneSpectrum.basicSet_bot]
    exact Set.disjoint_iff_inter_eq_empty.mp hdisj_b
  have hex_E : ∀ U : Cfam,
      ∃ (E : Set X) (hE : MeasurableSet E), MeasureAlgebra.mk μ E hE = b U := by
    intro U
    obtain ⟨⟨E, hE⟩, hEb⟩ := MeasureAlgebra.ofMeasurableSubtype_surjective μ (b U)
    exact ⟨E, hE, hEb⟩
  choose E hE_meas hE_mk using hex_E
  have hE_ne_zero : ∀ U : Cfam, μ (E U) ≠ 0 := by
    intro U h0
    apply hb_ne U
    rw [← hE_mk U]
    exact (MeasureAlgebra.mk_eq_bot_iff).mpr h0
  have hE_inter_zero : ∀ {U V : Cfam}, U ≠ V → μ (E U ∩ E V) = 0 := by
    intro U V hUV
    have hdisj : Disjoint (MeasureAlgebra.mk μ (E U) (hE_meas U))
        (MeasureAlgebra.mk μ (E V) (hE_meas V)) := by
      rw [hE_mk U, hE_mk V]
      exact hb_disj hUV
    exact (MeasureAlgebra.disjoint_mk_iff).mp hdisj
  let bad (p : A × ℕ) : Set Cfam :=
    {U : Cfam | ∃ g : Lp ℝ ⊤ μ, ‖g‖ ≤ 1 ∧
      (∀ᵐ x ∂μ, x ∉ E U → (g : X → ℝ) x = 0) ∧
      ((p.2 + 1 : ℝ)⁻¹) < |p.1.1 g|}
  have hbad_fin : ∀ p : A × ℕ, (bad p).Finite := by
    intro p
    by_contra hinf
    obtain ⟨F, hF_sub, hF_card⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (p.2 + 2)
    have hex_g : ∀ U : F, ∃ g : Lp ℝ ⊤ μ, ‖g‖ ≤ 1 ∧
        (∀ᵐ x ∂μ, x ∉ E U.1 → (g : X → ℝ) x = 0) ∧
        ((p.2 + 1 : ℝ)⁻¹) < |p.1.1 g| := fun U ↦ hF_sub U.2
    choose g hg_norm hg_supp hg_gt using hex_g
    let sgn (U : F) : ℝ := if 0 ≤ p.1.1 (g U) then 1 else -1
    let w : Lp ℝ ⊤ μ := ∑ U : F, sgn U • g U
    have hw_coe : (w : X → ℝ) =ᵐ[μ] fun x ↦ ∑ U : F, sgn U * (g U : X → ℝ) x := by
      have hsum : ∀ s : Finset F,
          ((∑ U ∈ s, sgn U • g U : Lp ℝ ⊤ μ) : X → ℝ) =ᵐ[μ]
            fun x ↦ ∑ U ∈ s, sgn U * (g U : X → ℝ) x := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            simp only [Finset.sum_empty]
            exact Lp.coeFn_zero ℝ ⊤ μ
        | @insert U s hU ih =>
            simp only [Finset.sum_insert hU]
            filter_upwards [Lp.coeFn_add (sgn U • g U) (∑ V ∈ s, sgn V • g V),
              Lp.coeFn_smul (sgn U) (g U), ih] with x hadd hsmul hih
            rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih]
      exact hsum Finset.univ
    have hae_norm_g : ∀ U : F, ∀ᵐ x ∂μ, |(g U : X → ℝ) x| ≤ 1 := fun U ↦
      (ae_abs_le_norm_of_Lp_top (g U)).mono fun x hx ↦ hx.trans (hg_norm U)
    have hae_disj : ∀ q : F × F, ∀ᵐ x ∂μ, q.1 ≠ q.2 → x ∉ E q.1.1 ∩ E q.2.1 := by
      intro q
      by_cases hq : q.1 = q.2
      · exact Filter.Eventually.of_forall fun _ hne ↦ absurd hq hne
      · have h0 : μ (E q.1.1 ∩ E q.2.1) = 0 := hE_inter_zero (Subtype.coe_ne_coe.mpr hq)
        have hae0 : ∀ᵐ x ∂μ, x ∉ E q.1.1 ∩ E q.2.1 := by
          rw [ae_iff]
          simpa using h0
        exact hae0.mono fun x hx _ ↦ hx
    have hw_norm : ‖w‖ ≤ 1 := by
      refine lp_top_norm_le_of_ae_bound zero_le_one ?_
      filter_upwards [hw_coe, Filter.eventually_all.mpr hae_norm_g,
        Filter.eventually_all.mpr hg_supp, Filter.eventually_all.mpr hae_disj] with
        x hwx hgn hgs hgd
      rw [hwx]
      by_cases hexU : ∃ U₀ : F, x ∈ E U₀.1
      · obtain ⟨U₀, hxU₀⟩ := hexU
        rw [Finset.sum_eq_single U₀]
        · rw [abs_mul]
          have hsgn_abs : |sgn U₀| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
          rw [hsgn_abs, one_mul]
          exact hgn U₀
        · intro U _ hUU₀
          have hnotE : x ∉ E U.1 := fun hxU ↦ hgd (U₀, U) hUU₀.symm ⟨hxU₀, hxU⟩
          rw [hgs U hnotE, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ U₀) hmem
      · push Not at hexU
        rw [Finset.sum_eq_zero fun U _ ↦ by rw [hgs U (hexU U), mul_zero], abs_zero]
        exact zero_le_one
    have hw_eval : ∑ U : F, |p.1.1 (g U)| = p.1.1 w := by
      dsimp [w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      dsimp [sgn]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
    have hF_nonempty : (Finset.univ : Finset F).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      have hcard_pos : 0 < Fintype.card F := by
        rw [Fintype.card_coe, hF_card]
        omega
      exact Fintype.card_pos_iff.mp hcard_pos
    have hsum_gt : (F.card : ℝ) * ((p.2 + 1 : ℝ)⁻¹) < ∑ U : F, |p.1.1 (g U)| := by
      have h1 : ∑ _U : F, ((p.2 + 1 : ℝ)⁻¹) < ∑ U : F, |p.1.1 (g U)| :=
        Finset.sum_lt_sum_of_nonempty hF_nonempty fun U _ ↦ hg_gt U
      simpa using h1
    have hgt_one : (1 : ℝ) < (F.card : ℝ) * ((p.2 + 1 : ℝ)⁻¹) := by
      rw [hF_card]
      push_cast
      have hpos : (0 : ℝ) < (p.2 : ℝ) + 1 := by positivity
      rw [← div_eq_mul_inv, one_lt_div hpos]
      linarith
    have hle_one : p.1.1 w ≤ 1 := by
      have hp1 : ‖p.1.1‖ = 1 := by simpa using hA_sph p.1.2
      calc p.1.1 w ≤ |p.1.1 w| := le_abs_self _
        _ ≤ ‖p.1.1‖ * ‖w‖ := by rw [← Real.norm_eq_abs]; exact p.1.1.le_opNorm w
        _ ≤ 1 * 1 := by rw [hp1]; exact mul_le_mul_of_nonneg_left hw_norm zero_le_one
        _ = 1 := mul_one 1
    linarith
  have hex_U₀ : ∃ U₀ : Cfam, ∀ (φ : StrongDual ℝ (Lp ℝ ⊤ μ)) (_ : φ ∈ A) (g : Lp ℝ ⊤ μ),
      (∀ᵐ x ∂μ, x ∉ E U₀ → (g : X → ℝ) x = 0) → φ g = 0 := by
    have hunion_lt : #(⋃ p : A × ℕ, bad p) < #Cfam := by
      by_cases hA_empty : IsEmpty A
      · simp [Set.iUnion_of_empty, pos_of_gt hCfam_gt]
      · have : Nonempty A := not_isEmpty_iff.mp hA_empty
        have hprod_le : #(A × ℕ) ≤ κ₀ := by
          rw [Cardinal.mk_prod, Cardinal.mk_denumerable ℕ]
          exact Cardinal.mul_le_of_le (le_max_right #A ℵ₀ : ℵ₀ ≤ κ₀)
            (by dsimp [κ₀]; simp) (by dsimp [κ₀]; simp)
        refine (Cardinal.mk_iUnion_le _).trans_lt ?_
        have hsup : (⨆ p : A × ℕ, #(bad p)) ≤ ℵ₀ :=
          ciSup_le fun p ↦ (Cardinal.lt_aleph0_iff_finite.mpr (hbad_fin p)).le
        calc #(A × ℕ) * (⨆ p : A × ℕ, #(bad p))
            ≤ κ₀ * ℵ₀ := mul_le_mul' hprod_le hsup
          _ = κ₀ := Cardinal.mul_eq_left (le_max_right _ _) (le_max_right _ _) (by simp)
          _ < #Cfam := hCfam_gt
    have hnot_univ : (⋃ p : A × ℕ, bad p) ≠ Set.univ := fun huniv ↦
      lt_irrefl #Cfam (by rwa [huniv, Cardinal.mk_univ] at hunion_lt)
    obtain ⟨U₀, hU₀_not⟩ := Set.nonempty_compl.mpr hnot_univ
    refine ⟨U₀, fun φ hφA g hg_supp ↦ ?_⟩
    by_contra hne
    have hg_pos : 0 < ‖g‖ := by
      by_contra hle0
      have hg0 : g = 0 := norm_le_zero_iff.mp (not_lt.mp hle0)
      rw [hg0, map_zero] at hne
      exact hne rfl
    let g' : Lp ℝ ⊤ μ := ‖g‖⁻¹ • g
    have hg'_norm : ‖g'‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le), inv_mul_cancel₀ hg_pos.ne']
    have hg'_supp : ∀ᵐ x ∂μ, x ∉ E U₀ → (g' : X → ℝ) x = 0 := by
      filter_upwards [Lp.coeFn_smul ‖g‖⁻¹ g, hg_supp] with x hsmul hsupp hx
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hsupp hx, mul_zero]
    have hφg'_pos : 0 < |φ g'| := by
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hg_pos)]
      exact mul_pos (inv_pos.mpr hg_pos) (abs_pos.mpr hne)
    obtain ⟨m, hm⟩ := exists_nat_gt (|φ g'|⁻¹)
    have hlt : ((m + 1 : ℝ)⁻¹) < |φ g'| := by
      rw [inv_lt_comm₀ (by positivity) hφg'_pos]
      linarith
    exact hU₀_not (Set.mem_iUnion.mpr ⟨(⟨φ, hφA⟩, m), ⟨g', hg'_norm, hg'_supp, hlt⟩⟩)
  obtain ⟨U₀, hU₀_ann⟩ := hex_U₀
  have hmem_y : MemLp ((E U₀).indicator (fun _ ↦ (1 : ℝ))) ⊤ μ :=
    memLp_top_of_bound
      (stronglyMeasurable_const.indicator (hE_meas U₀)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        by_cases hx : x ∈ E U₀
        · simp [hx]
        · simp [hx])
  let y : Lp ℝ ⊤ μ := hmem_y.toLp ((E U₀).indicator (fun _ ↦ (1 : ℝ)))
  have hy_coe : (y : X → ℝ) =ᵐ[μ] (E U₀).indicator (fun _ ↦ (1 : ℝ)) :=
    MemLp.coeFn_toLp hmem_y
  have hy_norm : ‖y‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine lp_top_norm_le_of_ae_bound zero_le_one ?_
      filter_upwards [hy_coe] with x hx
      rw [hx]
      by_cases hxE : x ∈ E U₀ <;> simp [hxE]
    · by_contra hlt
      push Not at hlt
      have hae_lt : ∀ᵐ x ∂μ, x ∉ E U₀ := by
        filter_upwards [ae_abs_le_norm_of_Lp_top y, hy_coe] with x hnorm hx hxE
        rw [hx, Set.indicator_of_mem hxE, abs_one] at hnorm
        linarith
      have h0 : μ (E U₀) = 0 := by
        rw [ae_iff] at hae_lt
        simpa using hae_lt
      exact hE_ne_zero U₀ h0
  let B : Set (Lp ℝ ⊤ μ) :=
    {f ∈ Metric.sphere (0 : Lp ℝ ⊤ μ) 1 | ∀ᵐ x ∂μ, x ∈ E U₀ → (f : X → ℝ) x = 0}
  refine ⟨B, y, fun _ hf ↦ hf.1, fun r hr ↦ ?_, mem_sphere_zero_iff_norm.mpr hy_norm,
    fun f hf ↦ ?_⟩
  · intro φ hφA
    have hφ1 : ‖φ‖ = 1 := by simpa using hA_sph hφA
    obtain ⟨f₀, hf₀_sph, hf₀_gt⟩ := exists_sphere_eval_ge_of_unit hφ1 hr.2
    have hf₀_norm : ‖f₀‖ = 1 := by simpa using hf₀_sph
    have hmem₁ : MemLp ((E U₀)ᶜ.indicator (f₀ : X → ℝ)) ⊤ μ := by
      refine memLp_top_of_bound
        ((Lp.stronglyMeasurable f₀).indicator (hE_meas U₀).compl).aestronglyMeasurable 1 ?_
      filter_upwards [ae_abs_le_norm_of_Lp_top f₀] with x hx
      rw [Real.norm_eq_abs]
      by_cases hxE : x ∈ E U₀
      · simp [hxE]
      · rw [Set.indicator_of_mem hxE]
        exact hx.trans hf₀_norm.le
    have hmem₂ : MemLp ((E U₀).indicator (f₀ : X → ℝ)) ⊤ μ := by
      refine memLp_top_of_bound
        ((Lp.stronglyMeasurable f₀).indicator (hE_meas U₀)).aestronglyMeasurable 1 ?_
      filter_upwards [ae_abs_le_norm_of_Lp_top f₀] with x hx
      rw [Real.norm_eq_abs]
      by_cases hxE : x ∈ E U₀
      · rw [Set.indicator_of_mem hxE]
        exact hx.trans hf₀_norm.le
      · simp [hxE]
    let f₁ : Lp ℝ ⊤ μ := hmem₁.toLp ((E U₀)ᶜ.indicator (f₀ : X → ℝ))
    let f₂ : Lp ℝ ⊤ μ := hmem₂.toLp ((E U₀).indicator (f₀ : X → ℝ))
    have hf₀_eq : f₀ = f₁ + f₂ := by
      rw [Lp.ext_iff]
      filter_upwards [Lp.coeFn_add f₁ f₂, MemLp.coeFn_toLp hmem₁, MemLp.coeFn_toLp hmem₂] with
        x hadd h1 h2
      rw [hadd, Pi.add_apply, h1, h2]
      exact (congrFun (Set.indicator_compl_add_self (E U₀) (f₀ : X → ℝ)) x).symm
    have hf₂_supp : ∀ᵐ x ∂μ, x ∉ E U₀ → (f₂ : X → ℝ) x = 0 := by
      filter_upwards [MemLp.coeFn_toLp hmem₂] with x h2 hxE
      rw [h2, Set.indicator_of_notMem hxE]
    have hφf₁ : φ f₁ = φ f₀ := by
      have h0 : φ f₂ = 0 := hU₀_ann φ hφA f₂ hf₂_supp
      rw [hf₀_eq, map_add, h0, add_zero]
    have hf₁_le1 : ‖f₁‖ ≤ 1 := by
      refine lp_top_norm_le_of_ae_bound zero_le_one ?_
      filter_upwards [MemLp.coeFn_toLp hmem₁, ae_abs_le_norm_of_Lp_top f₀] with x h1 hx
      rw [h1]
      by_cases hxE : x ∈ E U₀
      · simp [hxE]
      · rw [Set.indicator_of_mem hxE]
        exact hx.trans hf₀_norm.le
    have hf₁_pos : 0 < ‖f₁‖ := by
      by_contra hle0
      have hf₁0 : f₁ = 0 := norm_le_zero_iff.mp (not_lt.mp hle0)
      rw [hf₁0, map_zero] at hφf₁
      linarith [hr.1]
    refine ⟨‖f₁‖⁻¹ • f₁, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hf₁_pos.le), inv_mul_cancel₀ hf₁_pos.ne']
    · filter_upwards [Lp.coeFn_smul ‖f₁‖⁻¹ f₁, MemLp.coeFn_toLp hmem₁] with x hsmul h1 hxE
      rw [hsmul, Pi.smul_apply, smul_eq_mul, h1,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxE), mul_zero]
    · rw [map_smul, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hf₁_pos, mul_comm, hφf₁]
      have h1 : r * ‖f₁‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hf₁_le1 hr.1.le
      linarith
  · have hf_norm : ‖f‖ = 1 := by simpa using hf.1
    have hpm_sph : ∀ s : ℝ, |s| = 1 → f + s • y ∈ Metric.sphere (0 : Lp ℝ ⊤ μ) 1 := by
      intro s hs
      rw [mem_sphere_zero_iff_norm]
      refine le_antisymm ?_ ?_
      · refine lp_top_norm_le_of_ae_bound zero_le_one ?_
        filter_upwards [Lp.coeFn_add f (s • y), Lp.coeFn_smul s y,
          ae_abs_le_norm_of_Lp_top f, hf.2, hy_coe] with x hadd hsmul hfn hfs hyx
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hyx]
        by_cases hxE : x ∈ E U₀
        · simp [hfs hxE, hxE, hs]
        · simp only [Set.indicator_of_notMem hxE, mul_zero, add_zero]
          exact hfn.trans hf_norm.le
      · by_contra hlt
        push Not at hlt
        have hae_lt : ∀ᵐ x ∂μ, x ∉ E U₀ := by
          filter_upwards [ae_abs_le_norm_of_Lp_top (f + s • y), Lp.coeFn_add f (s • y),
            Lp.coeFn_smul s y, hf.2, hy_coe] with x hnorm hadd hsmul hfs hyx hxE
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hfs hxE, hyx,
            Set.indicator_of_mem hxE, mul_one, zero_add, hs] at hnorm
          linarith
        have h0 : μ (E U₀) = 0 := by
          rw [ae_iff] at hae_lt
          simpa using hae_lt
        exact hE_ne_zero U₀ h0
    refine ⟨?_, ?_⟩
    · simpa using hpm_sph 1 (abs_one)
    · have hsub_eq : f - y = f + (-1 : ℝ) • y := by rw [neg_one_smul, sub_eq_add_neg]
      rw [hsub_eq]
      exact hpm_sph (-1) (by norm_num)

end Examples

end Papers.arxiv_2302_14414
