module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Wilkinson, "Weyl Group Representation
   of Billiard Trajectories for One-dimensional Hard Sphere Dynamics", arXiv:2311.00446 (v1),
   https://arxiv.org/abs/2311.00446. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2311_00446.TangentBundle
public import Papers.arxiv_2311_00446.WeylGroupA

/-!
# Good Initial Data and Non-Binary $W$-Orbit (`arXiv:2311.00446v1`)

Formalizes Section 2.3 (Definition 2.1, good initial data $\mathcal{G}$, bad initial data
$\mathcal{B} = T\mathcal{Q} \setminus \mathcal{G}$, and the coordinate characterization of
the non-binary Weyl-group orbit) of Mark Wilkinson's preprint
*Weyl Group Representation of Billiard Trajectories for One-dimensional Hard Sphere Dynamics*
(`arXiv:2311.00446v1`).

## Main declarations

* `literalGoodFiber`, `literalGoodInitialData`: the literal Definition 2.1 predicates.
* `nonBinaryOrbit`, `mem_nonBinaryOrbit_iff`: the $W$-orbit of all non-binary boundary
  strata $\bigcup_{g \in W} g^{-1} \bigcup_{\gamma \in \Gamma \setminus \Gamma_2}
  \partial_\gamma\mathcal{Q}$ and its exact coordinate characterization.
* `goodFiber`, `goodInitialData`, `badInitialData`, `mem_goodInitialData_iff`,
  `mem_goodInitialData_iff_atMostOnePair`: repaired good initial data
  $\mathcal{G} \subset T\mathcal{Q}$ excluding persistent contacts and the non-binary $W$-orbit
  along the line $\ell(X, V)$.
* `goodInitialData_subset_tableTangentBundle`, `goodInitialData_subset_literalGoodInitialData`:
  inclusion of $\mathcal{G}$ in $T\mathcal{Q}$ and in the literal Definition 2.1 set.

## Source correspondence

* Section 2.3, Definition 2.1: `literalGoodFiber`, `literalGoodInitialData`, `nonBinaryOrbit`,
  `goodFiber`, `goodInitialData`, `badInitialData`.

## Formalization Notes

* Definition 2.1 omits $V \in T_X\mathcal{Q}$ in the displayed formula for $\mathcal{G}_X$,
  allows persistent contact $(X_0)_i = (X_0)_j$ with $(V_0)_i = (V_0)_j$, and excludes only
  $\bigcup_{\gamma \in \Gamma \setminus \Gamma_2} \partial_\gamma\mathcal{Q}$ rather than its
  $W$-orbit. `goodInitialData` repairs all three while remaining a subset of
  `literalGoodInitialData`. See `Papers/arxiv_2311_00446/Errata.lean`.
-/

namespace Papers.arxiv_2311_00446

public section

/-- Unrepaired velocity fiber $\mathcal{G}_X^{\mathrm{lit}} \subset \mathbb{R}^N$ avoiding
non-binary boundary strata in $\mathcal{Q}$. -/
def literalGoodFiber (N : ℕ) (X : ConfigSpace N) : Set (ConfigSpace N) :=
  {V : ConfigSpace N |
    ∀ s : ℝ, X + s • V ∉
      ⋃ (γ : Finset (Finset (Fin N))) (_ : IsChain N γ ∧ ¬ IsBinaryChain N γ),
        boundaryComponent N γ}

@[simp]
theorem mem_literalGoodFiber_iff {N : ℕ} {X V : ConfigSpace N} :
    V ∈ literalGoodFiber N X ↔
      ∀ s : ℝ, X + s • V ∉
        ⋃ (γ : Finset (Finset (Fin N))) (_ : IsChain N γ ∧ ¬ IsBinaryChain N γ),
          boundaryComponent N γ := by
  rfl

/-- Unrepaired bundle set $\bigsqcup_{X \in \mathcal{Q}} \mathcal{G}_X^{\mathrm{lit}}$. -/
def literalGoodInitialData (N : ℕ) : Set (ConfigSpace N × ConfigSpace N) :=
  {Z : ConfigSpace N × ConfigSpace N |
    Z.1 ∈ fundamentalTable N ∧ Z.2 ∈ literalGoodFiber N Z.1}

@[simp]
theorem mem_literalGoodInitialData_iff {N : ℕ} {Z : ConfigSpace N × ConfigSpace N} :
    Z ∈ literalGoodInitialData N ↔
      Z.1 ∈ fundamentalTable N ∧ Z.2 ∈ literalGoodFiber N Z.1 := by
  rfl

/-- The $W$-orbit of all non-binary boundary strata in $\mathbb{R}^N$:
$\bigcup_{g \in W} g^{-1} \bigcup_{\gamma \in \Gamma \setminus \Gamma_2}
\partial_\gamma\mathcal{Q}$. -/
noncomputable def nonBinaryOrbit (N : ℕ) : Set (ConfigSpace N) :=
  ⋃ (g : weylGroupA N) (γ : Finset (Finset (Fin N))) (_ : IsChain N γ ∧ ¬ IsBinaryChain N γ),
    (weylAction N g).symm '' boundaryComponent N γ

private theorem pair_finset_eq_min_max {N : ℕ} {u v : Fin N} (huv : u ≠ v) :
    ({min u v, max u v} : Finset (Fin N)) = {u, v} := by
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · simp [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
  · simp [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt), Finset.pair_comm]

private theorem three_distinct_to_two_pairs {N : ℕ} {Y : ConfigSpace N} {u v w : Fin N}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (heq1 : Y u = Y v) (heq2 : Y u = Y w) :
    ∃ i₁ j₁ i₂ j₂ : Fin N,
      i₁ < j₁ ∧ i₂ < j₂ ∧ (i₁, j₁) ≠ (i₂, j₂) ∧ Y i₁ = Y j₁ ∧ Y i₂ = Y j₂ := by
  let i₁ := min u v
  let j₁ := max u v
  let i₂ := min u w
  let j₂ := max u w
  have hij1 : i₁ < j₁ := min_lt_max.mpr huv
  have hij2 : i₂ < j₂ := min_lt_max.mpr huw
  have hne : (i₁, j₁) ≠ (i₂, j₂) := by
    intro h
    rcases Prod.mk.inj h with ⟨hi, hj⟩
    have hset : ({i₁, j₁} : Finset (Fin N)) = {i₂, j₂} := by rw [hi, hj]
    rw [pair_finset_eq_min_max huv, pair_finset_eq_min_max huw] at hset
    have hvmem : v ∈ ({u, w} : Finset (Fin N)) :=
      hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvmem
    rcases hvmem with rfl | rfl
    · exact huv rfl
    · exact hvw rfl
  have heqY1 : Y i₁ = Y j₁ := by
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · simpa [i₁, j₁, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] using heq1
    · simpa [i₁, j₁, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)] using heq1.symm
  have heqY2 : Y i₂ = Y j₂ := by
    rcases lt_or_gt_of_ne huw with hlt | hgt
    · simpa [i₂, j₂, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] using heq2
    · simpa [i₂, j₂, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)] using heq2.symm
  exact ⟨i₁, j₁, i₂, j₂, hij1, hij2, hne, heqY1, heqY2⟩

private theorem nonBinary_gamma_of_single_ge3 {N : ℕ} {X : ConfigSpace N}
    (hX : X ∈ fundamentalTable N) (hXbd : X ∈ tableBoundary N)
    {a b : Fin N} (hab : a.1 + 1 < b.1) (heqab : X a = X b) :
    ∃ γ : Finset (Finset (Fin N)),
      IsChain N γ ∧ ¬ IsBinaryChain N γ ∧ X ∈ boundaryComponent N γ := by
  have hXmon : Monotone X := mem_fundamentalTable_iff.mp hX
  let L := Finset.Icc a b
  refine ⟨{L}, ?_, ?_, ?_⟩
  · rw [isChain_def]
    refine ⟨Finset.singleton_nonempty L, ?_, ?_⟩
    · intro L' hL'
      rw [Finset.mem_singleton.mp hL', isLink_def]
      exact ⟨a, b, Fin.lt_def.mpr (by omega), rfl⟩
    · rw [Finset.coe_singleton]
      exact Set.pairwiseDisjoint_singleton _ _
  · intro hbin
    obtain ⟨i, hi, hγeq⟩ := isBinaryChain_iff.mp hbin
    have hLeq : L = {i, ⟨i.1 + 1, hi⟩} := Finset.singleton_injective hγeq
    have ha1 : a.1 + 1 < N := by have hb := b.2; omega
    let m : Fin N := ⟨a.1 + 1, ha1⟩
    have hsub3 : ({a, m, b} : Finset (Fin N)) ⊆ L := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_Icc.mpr ⟨le_rfl, Fin.le_def.mpr (by omega)⟩
      · exact Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by simp [m]),
          Fin.le_def.mpr (by simp [m]; omega)⟩
      · exact Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by omega), le_rfl⟩
    have ham : a ≠ m := Fin.ne_of_lt (Fin.lt_def.mpr (by simp [m]))
    have hmb : m ≠ b := Fin.ne_of_lt (Fin.lt_def.mpr hab)
    have hab' : a ≠ b := Fin.ne_of_lt (Fin.lt_def.mpr (by omega))
    have hc3 : ({a, m, b} : Finset (Fin N)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hmb]
      simp [ham, hab']
    have hle3 : 3 ≤ L.card := hc3 ▸ Finset.card_le_card hsub3
    have hle2 : L.card ≤ 2 := hLeq ▸ Finset.card_le_two
    omega
  · refine mem_boundaryComponent_iff.mpr ⟨hXbd, fun L' hL' u hu v hv => ?_⟩
    rw [Finset.mem_singleton.mp hL'] at hu hv
    rcases Finset.mem_Icc.mp hu with ⟨hau, hub⟩
    rcases Finset.mem_Icc.mp hv with ⟨hav, hvb⟩
    have hu_eq : X u = X a := le_antisymm ((hXmon hub).trans_eq heqab.symm) (hXmon hau)
    have hv_eq : X v = X a := le_antisymm ((hXmon hvb).trans_eq heqab.symm) (hXmon hav)
    exact hu_eq.trans hv_eq.symm

private theorem nonBinary_gamma_of_ordered_adj {N : ℕ} {X : ConfigSpace N}
    (hX : X ∈ fundamentalTable N) (hXbd : X ∈ tableBoundary N)
    {p₁ q₁ p₂ q₂ : Fin N} (hpq1 : p₁ < q₁) (hpq2 : p₂ < q₂)
    (hq1 : q₁.1 = p₁.1 + 1) (hq2 : q₂.1 = p₂.1 + 1) (hlt : p₁ < p₂)
    (heq1 : X p₁ = X q₁) (heq2 : X p₂ = X q₂) :
    ∃ γ : Finset (Finset (Fin N)),
      IsChain N γ ∧ ¬ IsBinaryChain N γ ∧ X ∈ boundaryComponent N γ := by
  have hXmon : Monotone X := mem_fundamentalTable_iff.mp hX
  by_cases hadj : p₂.1 = q₁.1
  · have hpq12 : p₁.1 + 1 < q₂.1 := by omega
    have hp2q1 : p₂ = q₁ := Fin.ext hadj
    exact nonBinary_gamma_of_single_ge3 hX hXbd hpq12 (heq1.trans (hp2q1 ▸ heq2))
  · have hdisj : Disjoint (Finset.Icc p₁ q₁) (Finset.Icc p₂ q₂) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := Finset.mem_Icc.mp hx1
      have h2 := Finset.mem_Icc.mp hx2
      have hle1 : x.1 ≤ q₁.1 := h1.2
      have hle2 : p₂.1 ≤ x.1 := h2.1
      have : p₁.1 < p₂.1 := hlt
      omega
    let γ : Finset (Finset (Fin N)) := {Finset.Icc p₁ q₁, Finset.Icc p₂ q₂}
    have hLne : Finset.Icc p₁ q₁ ≠ Finset.Icc p₂ q₂ := fun h => by
      have hp1_in : p₁ ∈ Finset.Icc p₁ q₁ := Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hpq1⟩
      have := Finset.disjoint_left.mp hdisj hp1_in
      rw [← h] at this
      exact this hp1_in
    refine ⟨γ, ?_, ?_, ?_⟩
    · rw [isChain_def]
      refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
      · intro L hL
        simp only [γ, Finset.mem_insert, Finset.mem_singleton] at hL
        rw [isLink_def]
        rcases hL with rfl | rfl
        · exact ⟨p₁, q₁, hpq1, rfl⟩
        · exact ⟨p₂, q₂, hpq2, rfl⟩
      · intro L₁ hL₁ L₂ hL₂ h12
        simp only [γ, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hL₁ hL₂
        rcases hL₁ with rfl | rfl <;> rcases hL₂ with rfl | rfl
        · exact absurd rfl h12
        · exact hdisj
        · exact hdisj.symm
        · exact absurd rfl h12
    · intro hbin
      obtain ⟨i, hi, hγeq⟩ := isBinaryChain_iff.mp hbin
      have hmem1 : Finset.Icc p₁ q₁ ∈ γ := Finset.mem_insert_self _ _
      have hmem2 : Finset.Icc p₂ q₂ ∈ γ :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [hγeq, Finset.mem_singleton] at hmem1 hmem2
      exact hLne (hmem1.trans hmem2.symm)
    · refine mem_boundaryComponent_iff.mpr ⟨hXbd, fun L hL u hu v hv => ?_⟩
      simp only [γ, Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl
      · rcases Finset.mem_Icc.mp hu with ⟨hpu, huq⟩
        rcases Finset.mem_Icc.mp hv with ⟨hpv, hvq⟩
        exact (le_antisymm ((hXmon huq).trans_eq heq1.symm) (hXmon hpu)).trans
          (le_antisymm ((hXmon hvq).trans_eq heq1.symm) (hXmon hpv)).symm
      · rcases Finset.mem_Icc.mp hu with ⟨hpu, huq⟩
        rcases Finset.mem_Icc.mp hv with ⟨hpv, hvq⟩
        exact (le_antisymm ((hXmon huq).trans_eq heq2.symm) (hXmon hpu)).trans
          (le_antisymm ((hXmon hvq).trans_eq heq2.symm) (hXmon hpv)).symm

private theorem nonBinary_gamma_of_monotone_two_pairs {N : ℕ} {X : ConfigSpace N}
    (hX : X ∈ fundamentalTable N) {p₁ q₁ p₂ q₂ : Fin N}
    (hpq1 : p₁ < q₁) (hpq2 : p₂ < q₂) (hne : (p₁, q₁) ≠ (p₂, q₂))
    (heq1 : X p₁ = X q₁) (heq2 : X p₂ = X q₂) :
    ∃ γ : Finset (Finset (Fin N)),
      IsChain N γ ∧ ¬ IsBinaryChain N γ ∧ X ∈ boundaryComponent N γ := by
  have hXbd : X ∈ tableBoundary N :=
    mem_tableBoundary_iff.mpr ⟨hX, fun hint => by
      have hst : StrictMono X := by rwa [interior_fundamentalTable, Set.mem_ofPred_eq] at hint
      exact ne_of_lt (hst hpq1) heq1⟩
  by_cases hgap1 : p₁.1 + 1 < q₁.1
  · exact nonBinary_gamma_of_single_ge3 hX hXbd hgap1 heq1
  · by_cases hgap2 : p₂.1 + 1 < q₂.1
    · exact nonBinary_gamma_of_single_ge3 hX hXbd hgap2 heq2
    · have hq1 : q₁.1 = p₁.1 + 1 := by have : p₁.1 < q₁.1 := hpq1; omega
      have hq2 : q₂.1 = p₂.1 + 1 := by have : p₂.1 < q₂.1 := hpq2; omega
      have hpne : p₁ ≠ p₂ := by
        intro hp
        exact hne (Prod.ext hp (Fin.ext (by rw [hq1, hq2, hp])))
      rcases lt_or_gt_of_ne hpne with hlt | hgt
      · exact nonBinary_gamma_of_ordered_adj hX hXbd hpq1 hpq2 hq1 hq2 hlt heq1 heq2
      · exact nonBinary_gamma_of_ordered_adj hX hXbd hpq2 hpq1 hq2 hq1 hgt heq2 heq1

/-- Exact coordinate characterization of the non-binary $W$-orbit: $Y$ lies in
`nonBinaryOrbit N` iff at least two distinct pairs of coordinates coincide. -/
theorem mem_nonBinaryOrbit_iff {N : ℕ} {Y : ConfigSpace N} :
    Y ∈ nonBinaryOrbit N ↔
      ∃ i₁ j₁ i₂ j₂ : Fin N,
        i₁ < j₁ ∧ i₂ < j₂ ∧ (i₁, j₁) ≠ (i₂, j₂) ∧ Y i₁ = Y j₁ ∧ Y i₂ = Y j₂ := by
  constructor
  · intro hY
    simp only [nonBinaryOrbit, Set.mem_iUnion, Set.mem_image, exists_prop] at hY
    rcases hY with ⟨g, γ, ⟨hchain, hnotbin⟩, X, hbd, hXY⟩
    obtain ⟨σ, rfl⟩ := (permMulEquivWeylGroupA N).surjective g
    have hX : X = permAction σ Y := by
      have hsym : X = weylAction N (permMulEquivWeylGroupA N σ) Y :=
        (weylAction N (permMulEquivWeylGroupA N σ)).symm_apply_eq.mp hXY
      simpa [weylAction_perm] using hsym
    have hXeq : ∀ i j : Fin N, X i = X j → Y (σ.symm i) = Y (σ.symm j) :=
      fun i j hij => by simpa [hX, permAction_apply] using hij
    rw [isChain_def] at hchain
    rcases hchain with ⟨hne, hlinks, hdisj⟩
    by_cases h3 : ∃ L ∈ γ, 3 ≤ L.card
    · rcases h3 with ⟨L, hL, hL3⟩
      have hLlink := hlinks L hL
      rw [isLink_def] at hLlink
      rcases hLlink with ⟨a, b, hab, rfl⟩
      have hab1 : a.1 + 1 < b.1 := by
        by_contra hle
        have hb : b.1 = a.1 + 1 := by have : a.1 < b.1 := hab; omega
        have hsub : Finset.Icc a b ⊆ {a, b} := by
          intro x hx
          have h1 := Finset.mem_Icc.mp hx
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          have hax : a.1 ≤ x.1 := h1.1
          have hxb : x.1 ≤ b.1 := h1.2
          omega
        have hle2 := (Finset.card_le_card hsub).trans Finset.card_le_two
        omega
      have ha1 : a.1 + 1 < N := by have hb := b.2; omega
      let m : Fin N := ⟨a.1 + 1, ha1⟩
      have haL : a ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hab⟩
      have hmL : m ∈ Finset.Icc a b :=
        Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by simp [m]), Fin.le_def.mpr (by simp [m]; omega)⟩
      have hbL : b ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_of_lt hab, le_rfl⟩
      have hbd2 := (mem_boundaryComponent_iff.mp hbd).2 (Finset.Icc a b) hL
      have ham_eq : Y (σ.symm a) = Y (σ.symm m) := hXeq a m (hbd2 a haL m hmL)
      have hab_eq : Y (σ.symm a) = Y (σ.symm b) := hXeq a b (hbd2 a haL b hbL)
      have ham_ne : σ.symm a ≠ σ.symm m :=
        σ.symm.injective.ne (Fin.ne_of_lt (Fin.lt_def.mpr (by simp [m])))
      have hab_ne : σ.symm a ≠ σ.symm b := σ.symm.injective.ne (Fin.ne_of_lt hab)
      have hmb_ne : σ.symm m ≠ σ.symm b :=
        σ.symm.injective.ne (Fin.ne_of_lt (Fin.lt_def.mpr hab1))
      exact three_distinct_to_two_pairs ham_ne hab_ne hmb_ne ham_eq hab_eq
    · push Not at h3
      have hcard_ge2 : 2 ≤ γ.card := by
        by_contra hlt
        have hcard1 : γ.card = 1 := by
          have := Finset.card_pos.mpr hne
          omega
        obtain ⟨L, rfl⟩ := Finset.card_eq_one.mp hcard1
        have hL_in : L ∈ ({L} : Finset (Finset (Fin N))) := Finset.mem_singleton_self L
        have hge2 := (hlinks L hL_in).two_le_card
        have hlt3 := h3 L hL_in
        have hLcard : L.card = 2 := by omega
        apply hnotbin
        rw [isBinaryChain_def]
        refine ⟨?_, ?_⟩
        · rw [isChain_def]
          exact ⟨Finset.singleton_nonempty L, hlinks, hdisj⟩
        · have hbi : ({L} : Finset (Finset (Fin N))).biUnion id = L := by ext x; simp
          rw [hbi]
          exact hLcard
      obtain ⟨L₁, hL₁, L₂, hL₂, hLne⟩ := Finset.one_lt_card.mp hcard_ge2
      have hdisj12 : Disjoint L₁ L₂ := hdisj hL₁ hL₂ hLne
      have hL1link := hlinks L₁ hL₁
      have hL2link := hlinks L₂ hL₂
      rw [isLink_def] at hL1link hL2link
      rcases hL1link with ⟨a₁, b₁, hab₁, rfl⟩
      rcases hL2link with ⟨a₂, b₂, hab₂, rfl⟩
      have ha₁ : a₁ ∈ Finset.Icc a₁ b₁ := Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hab₁⟩
      have hb₁ : b₁ ∈ Finset.Icc a₁ b₁ := Finset.mem_Icc.mpr ⟨le_of_lt hab₁, le_rfl⟩
      have ha₂ : a₂ ∈ Finset.Icc a₂ b₂ := Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hab₂⟩
      have hb₂ : b₂ ∈ Finset.Icc a₂ b₂ := Finset.mem_Icc.mpr ⟨le_of_lt hab₂, le_rfl⟩
      have hbd2 := (mem_boundaryComponent_iff.mp hbd).2
      have h1 : Y (σ.symm a₁) = Y (σ.symm b₁) := hXeq a₁ b₁ (hbd2 _ hL₁ a₁ ha₁ b₁ hb₁)
      have h2 : Y (σ.symm a₂) = Y (σ.symm b₂) := hXeq a₂ b₂ (hbd2 _ hL₂ a₂ ha₂ b₂ hb₂)
      let u₁ := σ.symm a₁
      let v₁ := σ.symm b₁
      let u₂ := σ.symm a₂
      let v₂ := σ.symm b₂
      have huv1 : u₁ ≠ v₁ := σ.symm.injective.ne (Fin.ne_of_lt hab₁)
      have huv2 : u₂ ≠ v₂ := σ.symm.injective.ne (Fin.ne_of_lt hab₂)
      let i₁ := min u₁ v₁
      let j₁ := max u₁ v₁
      let i₂ := min u₂ v₂
      let j₂ := max u₂ v₂
      refine ⟨i₁, j₁, i₂, j₂, min_lt_max.mpr huv1, min_lt_max.mpr huv2, ?_, ?_, ?_⟩
      · intro hpair
        have hi_eq : i₁ = i₂ := (Prod.ext_iff.mp hpair).1
        have hnotin : a₁ ∉ Finset.Icc a₂ b₂ := Finset.disjoint_left.mp hdisj12 ha₁
        have hbnotin : b₁ ∉ Finset.Icc a₂ b₂ := Finset.disjoint_left.mp hdisj12 hb₁
        have hu1_mem : i₁ = u₁ ∨ i₁ = v₁ := min_choice u₁ v₁
        have hu2_mem : i₂ = u₂ ∨ i₂ = v₂ := min_choice u₂ v₂
        rw [hi_eq] at hu1_mem
        rcases hu1_mem with h1' | h1' <;> rcases hu2_mem with h2' | h2'
        · exact hnotin ((σ.symm.injective (h2'.symm.trans h1')) ▸ ha₂)
        · exact hnotin ((σ.symm.injective (h2'.symm.trans h1')) ▸ hb₂)
        · exact hbnotin ((σ.symm.injective (h2'.symm.trans h1')) ▸ ha₂)
        · exact hbnotin ((σ.symm.injective (h2'.symm.trans h1')) ▸ hb₂)
      · rcases lt_or_gt_of_ne huv1 with h | h
        · simpa [i₁, j₁, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)] using h1
        · simpa [i₁, j₁, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)] using h1.symm
      · rcases lt_or_gt_of_ne huv2 with h | h
        · simpa [i₂, j₂, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)] using h2
        · simpa [i₂, j₂, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)] using h2.symm
  · rintro ⟨i₁, j₁, i₂, j₂, hij1, hij2, hne, heq1, heq2⟩
    obtain ⟨g, hX⟩ := exists_weylAction_mem_fundamentalTable Y
    obtain ⟨σ, rfl⟩ := (permMulEquivWeylGroupA N).surjective g
    let X := weylAction N (permMulEquivWeylGroupA N σ) Y
    have hX_perm : X = permAction σ Y := weylAction_perm σ Y
    have hX_apply : ∀ k, X (σ k) = Y k := fun k => by
      simp [hX_perm, permAction_apply]
    let p₁ := min (σ i₁) (σ j₁)
    let q₁ := max (σ i₁) (σ j₁)
    let p₂ := min (σ i₂) (σ j₂)
    let q₂ := max (σ i₂) (σ j₂)
    have hne1 : σ i₁ ≠ σ j₁ := σ.injective.ne (ne_of_lt hij1)
    have hne2 : σ i₂ ≠ σ j₂ := σ.injective.ne (ne_of_lt hij2)
    have hpq1 : p₁ < q₁ := min_lt_max.mpr hne1
    have hpq2 : p₂ < q₂ := min_lt_max.mpr hne2
    have hpq_ne : (p₁, q₁) ≠ (p₂, q₂) := by
      intro hp
      rcases Prod.mk.inj hp with ⟨hp1, hp2⟩
      have hset : ({p₁, q₁} : Finset (Fin N)) = {p₂, q₂} := by rw [hp1, hp2]
      rw [pair_finset_eq_min_max hne1, pair_finset_eq_min_max hne2] at hset
      have hi1_mem : σ i₁ ∈ ({σ i₂, σ j₂} : Finset (Fin N)) :=
        hset ▸ Finset.mem_insert_self _ _
      have hj1_mem : σ j₁ ∈ ({σ i₂, σ j₂} : Finset (Fin N)) :=
        hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi1_mem hj1_mem
      rcases hi1_mem with h1 | h1 <;> rcases hj1_mem with h2 | h2
      · exact hne1 (h1.trans h2.symm)
      · exact hne (Prod.ext (σ.injective h1) (σ.injective h2))
      · have hi : i₁ = j₂ := σ.injective h1
        have hj : j₁ = i₂ := σ.injective h2
        have hlt_i : i₂ < j₂ := hij2
        have hlt_1 : i₁ < j₁ := hij1
        omega
      · exact hne1 (h1.trans h2.symm)
    have hXp1 : X p₁ = X q₁ := by
      rcases lt_or_gt_of_ne hne1 with h | h
      · simp [p₁, q₁, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), hX_apply, heq1]
      · simp [p₁, q₁, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), hX_apply, heq1.symm]
    have hXp2 : X p₂ = X q₂ := by
      rcases lt_or_gt_of_ne hne2 with h | h
      · simp [p₂, q₂, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), hX_apply, heq2]
      · simp [p₂, q₂, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), hX_apply, heq2.symm]
    obtain ⟨γ, hchain, hnotbin, hbd⟩ :=
      nonBinary_gamma_of_monotone_two_pairs hX hpq1 hpq2 hpq_ne hXp1 hXp2
    simp only [nonBinaryOrbit, Set.mem_iUnion, Set.mem_image, exists_prop]
    refine ⟨permMulEquivWeylGroupA N σ, γ, ⟨hchain, hnotbin⟩, X, hbd, ?_⟩
    exact (weylAction N (permMulEquivWeylGroupA N σ)).symm_apply_apply Y

/-- Repaired velocity fiber $\mathcal{G}_X \subset T_X\mathcal{Q}$ excluding persistent
contacts and trajectories hitting the non-binary $W$-orbit. -/
def goodFiber (N : ℕ) (X : ConfigSpace N) : Set (ConfigSpace N) :=
  {V ∈ tangentFiber N X |
    (∀ i j : Fin N, i < j → X i ≠ X j ∨ V i ≠ V j) ∧
      ∀ s : ℝ, X + s • V ∉ nonBinaryOrbit N}

@[simp]
theorem mem_goodFiber_iff {N : ℕ} {X V : ConfigSpace N} :
    V ∈ goodFiber N X ↔
      V ∈ tangentFiber N X ∧
        (∀ i j : Fin N, i < j → X i ≠ X j ∨ V i ≠ V j) ∧
          ∀ s : ℝ, X + s • V ∉ nonBinaryOrbit N := by
  rfl

/-- Repaired good initial data $\mathcal{G} \subset T\mathcal{Q}$ leading only to isolated
binary collisions. -/
def goodInitialData (N : ℕ) : Set (ConfigSpace N × ConfigSpace N) :=
  {Z ∈ tableTangentBundle N |
    (∀ i j : Fin N, i < j → Z.1 i ≠ Z.1 j ∨ Z.2 i ≠ Z.2 j) ∧
      ∀ s : ℝ, Z.1 + s • Z.2 ∉ nonBinaryOrbit N}

@[simp]
theorem mem_goodInitialData_iff {N : ℕ} {Z : ConfigSpace N × ConfigSpace N} :
    Z ∈ goodInitialData N ↔
      Z ∈ tableTangentBundle N ∧
        (∀ i j : Fin N, i < j → Z.1 i ≠ Z.1 j ∨ Z.2 i ≠ Z.2 j) ∧
          ∀ s : ℝ, Z.1 + s • Z.2 ∉ nonBinaryOrbit N := by
  rfl

/-- Fiberwise decomposition $\mathcal{G} = \bigsqcup_{X \in \mathcal{Q}} \mathcal{G}_X$. -/
theorem mem_goodInitialData_iff_fiber {N : ℕ} {Z : ConfigSpace N × ConfigSpace N} :
    Z ∈ goodInitialData N ↔ Z.1 ∈ fundamentalTable N ∧ Z.2 ∈ goodFiber N Z.1 := by
  simp [mem_goodInitialData_iff, mem_tableTangentBundle_iff, mem_goodFiber_iff]
  tauto

/-- Repaired $\mathcal{G}$ sits inside $T\mathcal{Q}$. -/
theorem goodInitialData_subset_tableTangentBundle (N : ℕ) :
    goodInitialData N ⊆ tableTangentBundle N := fun _ h => (mem_goodInitialData_iff.mp h).1

/-- Repaired $\mathcal{G}$ sits inside the unrepaired initial data set
$\mathcal{G}_{\mathrm{lit}}$. -/
theorem goodInitialData_subset_literalGoodInitialData (N : ℕ) :
    goodInitialData N ⊆ literalGoodInitialData N := by
  rintro ⟨X, V⟩ hZ
  rcases mem_goodInitialData_iff.mp hZ with ⟨hT, _, hline⟩
  refine mem_literalGoodInitialData_iff.mpr
    ⟨(mem_tableTangentBundle_iff.mp hT).1, fun s hs => ?_⟩
  apply hline s
  simp only [nonBinaryOrbit, Set.mem_iUnion, Set.mem_image, exists_prop]
  simp only [Set.mem_iUnion, exists_prop] at hs
  rcases hs with ⟨γ, hγ, hbd⟩
  refine ⟨1, γ, hγ, X + s • V, hbd, ?_⟩
  rw [← weylAction_inv_eq_symm, inv_one, weylAction_one]

/-- Coordinate condition for `goodInitialData` showing that at every time $s \in \mathbb{R}$, at
most one pair of spheres coincides. -/
theorem mem_goodInitialData_iff_atMostOnePair {N : ℕ} {Z : ConfigSpace N × ConfigSpace N} :
    Z ∈ goodInitialData N ↔
      Z ∈ tableTangentBundle N ∧
        (∀ i j : Fin N, i < j → Z.1 i ≠ Z.1 j ∨ Z.2 i ≠ Z.2 j) ∧
          ∀ s : ℝ, ∀ i₁ j₁ i₂ j₂ : Fin N,
            i₁ < j₁ → i₂ < j₂ → (i₁, j₁) ≠ (i₂, j₂) →
              ¬ ((Z.1 + s • Z.2) i₁ = (Z.1 + s • Z.2) j₁ ∧
                  (Z.1 + s • Z.2) i₂ = (Z.1 + s • Z.2) j₂) := by
  simp only [mem_goodInitialData_iff, mem_nonBinaryOrbit_iff]
  constructor
  · rintro ⟨hT, hnp, hline⟩
    refine ⟨hT, hnp, fun s i₁ j₁ i₂ j₂ hij1 hij2 hne ⟨h1, h2⟩ => ?_⟩
    exact hline s ⟨i₁, j₁, i₂, j₂, hij1, hij2, hne, h1, h2⟩
  · rintro ⟨hT, hnp, h⟩
    refine ⟨hT, hnp, fun s ⟨i₁, j₁, i₂, j₂, hij1, hij2, hne, h1, h2⟩ => ?_⟩
    exact h s i₁ j₁ i₂ j₂ hij1 hij2 hne ⟨h1, h2⟩

/-- The bad initial data set $\mathcal{B} := T\mathcal{Q} \setminus \mathcal{G}$. -/
def badInitialData (N : ℕ) : Set (ConfigSpace N × ConfigSpace N) :=
  tableTangentBundle N \ goodInitialData N

theorem badInitialData_def (N : ℕ) :
    badInitialData N = tableTangentBundle N \ goodInitialData N := by
  rfl

end

end Papers.arxiv_2311_00446
