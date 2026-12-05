module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Seth Ireland, "A Bijection Between Strongly Stable and Totally Symmetric Partitions",
arXiv:2302.02505 (v1), https://arxiv.org/abs/2302.02505v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2302_02505.Defs

/-!
# Sections 3–4: Artinian Monomial Ideals and the Complement Correspondence

Formalization of Sections 3 and 4 of Seth Ireland's paper
*A Bijection Between Strongly Stable and Totally Symmetric Partitions* (`arXiv:2302.02505v1`),
covering characterizations of descending strongly stable, Borel-fixed, and symmetric monomial
ideals, pure-power degree bounds for $\mathcal{B}_d(n)$ and $\mathcal{T}_d(n)$, the complement
bijection $\varphi : \mathcal{A}_d(n) \simeq \mathcal{P}_d(n)$ and its restrictions to
$\mathcal{B}_d(n) \simeq \tilde{\mathcal{B}}_d(n)$ and
$\mathcal{T}_d(n) \simeq \tilde{\mathcal{T}}_d(n)$, and the boundary witness for the arm-length
claim in the proof of Proposition 4.5.

## Main declarations

- **Section 3 characterizations and pure-power bounds**:
  - `Papers.arxiv_2302_02505.isDescStronglyStable_iff_isBorelFixed`,
    `Papers.arxiv_2302_02505.isDescStronglyStable_of_minimalGenerators`,
    `Papers.arxiv_2302_02505.isDescStronglyStable_iff_closed_under_borelMove`,
    `Papers.arxiv_2302_02505.existsUnique_minimal_borelGenerators`,
    `Papers.arxiv_2302_02505.mem_minimalBorelExponents_iff_not_div_and_not_shift`,
    `Papers.arxiv_2302_02505.isSymmetricIdeal_iff_minimalGenerators_closed`.
  - `Papers.arxiv_2302_02505.single_last_mem_of_mem_stronglyStableIdealSet`,
    `Papers.arxiv_2302_02505.degree_le_of_mem_stronglyStableIdealSet`,
    `Papers.arxiv_2302_02505.le_of_single_mem_stronglyStableIdealSet`.
  - `Papers.arxiv_2302_02505.single_last_mem_of_mem_symmetricIdealSet`,
    `Papers.arxiv_2302_02505.eq_of_single_mem_symmetricIdealSet`.
- **Section 4 complement correspondence $\varphi$ and restrictions**:
  - `Papers.arxiv_2302_02505.idealToPartition`,
    `Papers.arxiv_2302_02505.mem_idealToPartition_iff`,
    `Papers.arxiv_2302_02505.partitionToIdeal`,
    `Papers.arxiv_2302_02505.mem_partitionToIdeal_iff`,
    `Papers.arxiv_2302_02505.artinianIdealEquivPartition`,
    `Papers.arxiv_2302_02505.artinianIdealEquivPartition_apply`,
    `Papers.arxiv_2302_02505.artinianIdealEquivPartition_symm_apply`.
  - `Papers.arxiv_2302_02505.isDescStronglyStable_iff_idealToPartition`,
    `Papers.arxiv_2302_02505.stronglyStableIdealEquivPartition`,
    `Papers.arxiv_2302_02505.stronglyStableIdealEquivPartition_coe_apply`,
    `Papers.arxiv_2302_02505.stronglyStableIdealEquivPartition_coe_symm_apply`,
    `Papers.arxiv_2302_02505.prop4_5_proof_armLength_counterexample`.
  - `Papers.arxiv_2302_02505.isSymmetricIdeal_iff_idealToPartition`,
    `Papers.arxiv_2302_02505.symmetricIdealEquivPartition`,
    `Papers.arxiv_2302_02505.symmetricIdealEquivPartition_coe_apply`,
    `Papers.arxiv_2302_02505.symmetricIdealEquivPartition_coe_symm_apply`.

## Source correspondence

Corresponds to Sections 3 and 4 (lines 239–434) of `main.tex`
(`arXiv:2302.02505v1`):
- **Section 3 (lines 239–357)**:
  - Prop 3.2 (lines 256–258): `isDescStronglyStable_iff_isBorelFixed`.
  - Prop 3.3 (lines 262–264): `isDescStronglyStable_of_minimalGenerators`.
  - Def 3.5–3.6 ↔ Def 3.1 (lines 274–280, 294):
    `isDescStronglyStable_iff_closed_under_borelMove`.
  - Prop 3.8 (lines 286–288): `existsUnique_minimal_borelGenerators`.
  - Prop 3.9 (lines 290–292): `mem_minimalBorelExponents_iff_not_div_and_not_shift`.
  - Prop 3.12 (lines 307–315): `isSymmetricIdeal_iff_minimalGenerators_closed`.
  - Prop 3.15 (lines 342–348): `single_last_mem_of_mem_stronglyStableIdealSet`,
    `degree_le_of_mem_stronglyStableIdealSet`, `le_of_single_mem_stronglyStableIdealSet`.
  - Prop 3.16 (lines 350–356): `single_last_mem_of_mem_symmetricIdealSet`,
    `eq_of_single_mem_symmetricIdealSet`.
- **Section 4 (lines 360–434)**:
  - Prop 4.1 (lines 362–370): `idealToPartition`, `mem_idealToPartition_iff`.
  - Prop 4.2 (lines 372–380): `partitionToIdeal`, `mem_partitionToIdeal_iff`.
  - Bijection $\varphi : \mathcal{A}_d(n) \to \mathcal{P}_d(n)$ (lines 382–386):
    `artinianIdealEquivPartition`, `artinianIdealEquivPartition_apply`,
    `artinianIdealEquivPartition_symm_apply`.
  - Prop 4.5 (lines 409–421): `isDescStronglyStable_iff_idealToPartition` and
    `prop4_5_proof_armLength_counterexample`.
  - Prop 4.6 (lines 423–431): `isSymmetricIdeal_iff_idealToPartition`.
  - Restricted bijections (lines 433–434): `stronglyStableIdealEquivPartition`,
    `symmetricIdealEquivPartition`.

## Formalization Notes

In the proof of Proposition 4.5 (`main.tex`, line 420), the claim
that $\tilde{\alpha} = (a_1, \dots, a_j - 1, \dots, a_d) \in \varphi(I)$ has $j$-th arm length
$h_j = 1$ fails when $a_j = 1$ (where $h_j = 0$); `prop4_5_proof_armLength_counterexample` exhibits
$I = (X_0, X_1) \in \mathcal{B}_2(1)$ with minimal generator $e_1$ and $(0, 0) \in \varphi(I)$
having `armLength 0 1 = 0`. The proposition statement itself
(`isDescStronglyStable_iff_idealToPartition`) is true and proved directly via the exchange
characterization.
-/

public section

namespace Papers.arxiv_2302_02505

/-! ### 1. Section 3: Strongly stable, Borel-fixed, and symmetric Artinian monomial ideals -/

section Section3Ideals

open PaperLib MvPolynomial PaperLib.MvPolynomial

/-- **Proposition 3.2** (`arXiv:2302.02505v1`, Section 3): over a field $K$ of characteristic zero,
a monomial ideal $I \subset K[x_0, \dots, x_{d-1}]$ is descending strongly stable if and only if
it is Borel-fixed. -/
theorem isDescStronglyStable_iff_isBorelFixed {d : ℕ} {K : Type*} [Field K] [CharZero K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hM : IsMonomialIdeal I) :
    IsDescStronglyStable I ↔ IsBorelFixed I :=
  isDescStronglyStable_iff_isBorelFixed_of_isMonomialIdeal hM

/-- **Proposition 3.3** (`arXiv:2302.02505v1`, Section 3): a monomial ideal $I$ is descending
strongly stable if every minimal monomial generator $\mathbf{x}^\alpha \in G(I)$ satisfies
$\mathbf{x}^\alpha x_i / x_j \in I$ for all $i < j$ with $x_j \mid \mathbf{x}^\alpha$. -/
theorem isDescStronglyStable_of_minimalGenerators {d : ℕ} {R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial (Fin d) R)} (hI : IsMonomialIdeal I)
    (hgen : ∀ α ∈ minimalMonomialExponents I, ∀ i j : Fin d, i < j → 0 < α j →
      monomial (α - Finsupp.single j 1 + Finsupp.single i 1) (1 : R) ∈ I) :
    IsDescStronglyStable I :=
  isDescStronglyStable_of_minimalMonomialExponents hI hgen

/-- **Definitions 3.5–3.6** (`arXiv:2302.02505v1`, Section 3, line 294): a monomial ideal $I$ is
descending strongly stable if and only if it is closed under Borel moves. -/
theorem isDescStronglyStable_iff_closed_under_borelMove {d : ℕ} {R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial (Fin d) R)} :
    IsDescStronglyStable I ↔
      IsMonomialIdeal I ∧
        ∀ α β : Fin d →₀ ℕ, BorelMove α β → monomial α (1 : R) ∈ I → monomial β (1 : R) ∈ I := by
  refine ⟨fun hI ↦ ⟨hI.isMonomialIdeal, fun _ _ hmove hα ↦ hmove.monomial_mem hI hα⟩,
    fun ⟨hM, hmove⟩ ↦ ⟨hM, fun α i j hij hαj hα ↦ ?_⟩⟩
  exact hmove α _ (BorelMove.step (borelStep_iff.mpr ⟨i, j, hij, hαj, rfl⟩)) hα

/-- **Proposition 3.8** (`arXiv:2302.02505v1`, Section 3): every descending strongly stable ideal
$I$ has a unique minimal set of Borel generators `minimalBorelExponents I`. -/
theorem existsUnique_minimal_borelGenerators {d : ℕ} {R : Type*} [CommSemiring R] [Nontrivial R]
    {I : Ideal (MvPolynomial (Fin d) R)} (hI : IsDescStronglyStable I) :
    ∃! B : Set (Fin d →₀ ℕ),
      borelClosure R B = I ∧ ∀ A : Set (Fin d →₀ ℕ), borelClosure R A = I → B ⊆ A := by
  refine ⟨minimalBorelExponents I, ⟨hI.borelClosure_minimalBorelExponents, fun A hA ↦
    hI.minimalBorelExponents_subset_of_borelClosure_eq hA⟩, fun B ⟨hB, hBmin⟩ ↦ ?_⟩
  exact Set.Subset.antisymm
    (hBmin (minimalBorelExponents I) hI.borelClosure_minimalBorelExponents)
    (hI.minimalBorelExponents_subset_of_borelClosure_eq hB)

/-- **Proposition 3.9** (`arXiv:2302.02505v1`, Section 3): for a descending strongly stable ideal
$I$ and $\mathbf{x}^\alpha \in I$, $\alpha$ is a minimal Borel generator of $I$ if and only if
for every $q$ with $\alpha_q > 0$, neither $\mathbf{x}^\alpha / x_q$ nor (when $q + 1 < d$)
$\mathbf{x}^\alpha x_{q+1} / x_q$ lies in $I$. -/
theorem mem_minimalBorelExponents_iff_not_div_and_not_shift {d : ℕ} {R : Type*} [CommSemiring R]
    [Nontrivial R] {I : Ideal (MvPolynomial (Fin d) R)} (hI : IsDescStronglyStable I)
    {α : Fin d →₀ ℕ} (hα : monomial α (1 : R) ∈ I) :
    α ∈ minimalBorelExponents I ↔
      ∀ q : Fin d, 0 < α q →
        monomial (α - Finsupp.single q 1) (1 : R) ∉ I ∧
          ∀ hq : q.val + 1 < d,
            monomial (α - Finsupp.single q 1 + Finsupp.single ⟨q.val + 1, hq⟩ 1) (1 : R) ∉ I := by
  simpa only [mem_monomialUpperSet_iff] using
    hI.mem_minimalBorelExponents_iff (mem_monomialUpperSet_iff.mpr hα)

/-- **Proposition 3.12** (`arXiv:2302.02505v1`, Section 3): a monomial ideal $I$ is symmetric if
and only if its minimal monomial generating set `minimalMonomialExponents I` is closed under
permutations of the variables. -/
theorem isSymmetricIdeal_iff_minimalGenerators_closed {d : ℕ} {R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial (Fin d) R)} (hM : IsMonomialIdeal I) :
    IsSymmetricIdeal I ↔
      ∀ α ∈ minimalMonomialExponents I, ∀ σ : Equiv.Perm (Fin d),
        α.mapDomain σ ∈ minimalMonomialExponents I :=
  isSymmetricIdeal_iff_minimalMonomialExponents hM

/-- For `0 < d`, `0 < n`, and `I ∈ stronglyStableIdealSet K d n`, the last pure power
`Finsupp.single ⟨d - 1, _⟩ n` belongs to `minimalMonomialExponents I`. -/
theorem single_last_mem_of_mem_stronglyStableIdealSet {K : Type*} [Field K] {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : I ∈ stronglyStableIdealSet K d n) :
    Finsupp.single ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ n ∈ minimalMonomialExponents I := by
  set last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  obtain ⟨hArt, hss⟩ := mem_stronglyStableIdealSet_iff.mp hI
  obtain ⟨_, hpow, j₀, hj₀⟩ := (mem_artinianMonomialIdealSet_iff hn).mp hArt
  have hmemU : Finsupp.single last n ∈ monomialUpperSet I := by
    rw [mem_monomialUpperSet_iff, ← X_pow_eq_monomial]
    exact hpow last
  obtain ⟨α, hαmin, hαle⟩ := exists_minimalMonomialExponents_le hmemU
  have hpure : isPurePower α last := fun i hi ↦
    Nat.eq_zero_of_le_zero ((hαle i).trans (by rw [Finsupp.single_eq_of_ne hi]))
  obtain ⟨k, rfl⟩ := isPurePower_iff_exists_single.mp hpure
  have hkn : k ≤ n := by simpa using hαle last
  have hlast_pow : X last ^ k ∈ I := by
    rw [X_pow_eq_monomial]
    exact hαmin.prop
  have hnk : n ≤ k := hss.le_of_single_mem_minimalMonomialExponents hd hlast_pow hj₀
  have hkeq : k = n := le_antisymm hkn hnk
  rwa [← hkeq]

/-- **Proposition 3.15 (degree bound)** (`arXiv:2302.02505v1`, Section 3): for `0 < d`, `0 < n`,
and `I ∈ stronglyStableIdealSet K d n`, every minimal monomial exponent of `I` has total degree
at most `n`. -/
theorem degree_le_of_mem_stronglyStableIdealSet {K : Type*} [Field K] {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : I ∈ stronglyStableIdealSet K d n) {α : Fin d →₀ ℕ}
    (hα : α ∈ minimalMonomialExponents I) : α.degree ≤ n := by
  obtain ⟨hArt, hss⟩ := mem_stronglyStableIdealSet_iff.mp hI
  obtain ⟨_, hpow, _⟩ := (mem_artinianMonomialIdealSet_iff hn).mp hArt
  exact hss.degree_le_of_mem_minimalMonomialExponents hd (hpow _) hα

/-- **Proposition 3.15** (`arXiv:2302.02505v1`, Section 3): for `0 < d`, `0 < n`, and
`I ∈ stronglyStableIdealSet K d n`, every pure-power minimal generator
`Finsupp.single j k ∈ minimalMonomialExponents I` satisfies `k ≤ n`. -/
theorem le_of_single_mem_stronglyStableIdealSet {K : Type*} [Field K] {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : I ∈ stronglyStableIdealSet K d n) {j : Fin d} {k : ℕ}
    (hjk : Finsupp.single j k ∈ minimalMonomialExponents I) : k ≤ n := by
  simpa only [Finsupp.degree_single] using degree_le_of_mem_stronglyStableIdealSet hd hn hI hjk

/-- For `0 < d`, `0 < n`, and `I ∈ symmetricIdealSet K d n`, the last pure power
`Finsupp.single ⟨d - 1, _⟩ n` belongs to `minimalMonomialExponents I`. -/
theorem single_last_mem_of_mem_symmetricIdealSet {K : Type*} [Field K] {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : I ∈ symmetricIdealSet K d n) :
    Finsupp.single ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ n ∈ minimalMonomialExponents I := by
  set last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  obtain ⟨hArt, hsym⟩ := mem_symmetricIdealSet_iff.mp hI
  obtain ⟨hM, _, j₀, hj₀⟩ := (mem_artinianMonomialIdealSet_iff hn).mp hArt
  have hcl := (isSymmetricIdeal_iff_minimalMonomialExponents hM).mp hsym
  have hswap := hcl (Finsupp.single j₀ n) hj₀ (Equiv.swap j₀ last)
  simpa [Finsupp.mapDomain_single] using hswap

/-- **Proposition 3.16** (`arXiv:2302.02505v1`, Section 3): for `0 < d`, `0 < n`, and
`I ∈ symmetricIdealSet K d n`, every pure-power minimal generator
`Finsupp.single j k ∈ minimalMonomialExponents I` has degree `k = n`. -/
theorem eq_of_single_mem_symmetricIdealSet {K : Type*} [Field K] {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : I ∈ symmetricIdealSet K d n) {j : Fin d} {k : ℕ}
    (hjk : Finsupp.single j k ∈ minimalMonomialExponents I) : k = n := by
  set last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  obtain ⟨hArt, hsym⟩ := mem_symmetricIdealSet_iff.mp hI
  have hM : IsMonomialIdeal I := hArt.1
  have hlast := single_last_mem_of_mem_symmetricIdealSet hd hn hI
  have hcl := (isSymmetricIdeal_iff_minimalMonomialExponents hM).mp hsym
  have hjn : Finsupp.single j n ∈ minimalMonomialExponents I := by
    have hswap := hcl (Finsupp.single last n) hlast (Equiv.swap last j)
    simpa [Finsupp.mapDomain_single] using hswap
  rcases le_total k n with hkn | hnk
  · have heq := hjn.eq_of_le hjk.prop (Finsupp.single_mono hkn)
    have hval := DFunLike.congr_fun heq j
    simpa using hval
  · have heq := hjk.eq_of_le hjn.prop (Finsupp.single_mono hnk)
    have hval := DFunLike.congr_fun heq j
    simpa using hval.symm

end Section3Ideals

/-! ### 2. Section 4: Complement bijection between Artinian monomial ideals and partitions -/

section Section4Bijection

open PaperLib MvPolynomial PaperLib.MvPolynomial

private lemma equivFunOnFinite_symm_apply {d : ℕ} (α : Fin d → ℕ) (k : Fin d) :
    Finsupp.equivFunOnFinite.symm α k = α k := rfl

private lemma equivFunOnFinite_symm_update_exchange {d : ℕ} (β : Fin d → ℕ) {i j : Fin d}
    (hij : i < j) :
    Finsupp.equivFunOnFinite.symm
        (Function.update (Function.update β j (β j - 1)) i (β i + 1)) =
      Finsupp.equivFunOnFinite.symm β - Finsupp.single j 1 + Finsupp.single i 1 := by
  ext k
  rw [equivFunOnFinite_symm_apply, Finsupp.add_apply, Finsupp.tsub_apply,
    equivFunOnFinite_symm_apply]
  by_cases hki : k = i
  · subst hki
    rw [Function.update_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (ne_of_lt hij),
      Nat.sub_zero]
  · rw [Function.update_of_ne hki, Finsupp.single_eq_of_ne hki, add_zero]
    by_cases hkj : k = j
    · subst hkj
      rw [Function.update_self, Finsupp.single_eq_same]
    · rw [Function.update_of_ne hkj, Finsupp.single_eq_of_ne hkj, Nat.sub_zero]

/-- **Proposition 4.1** (`arXiv:2302.02505v1`, Section 4): the partition
$\varphi(I) = \{\alpha \in \mathbb{N}^d \mid \mathbf{x}^\alpha \notin I\} \in \mathcal{P}_d(n)$
associated to an Artinian monomial ideal $I \in \mathcal{A}_d(n)$. -/
noncomputable def idealToPartition {d n : ℕ} (hn : 0 < n) {K : Type*} [Field K]
    (I : artinianMonomialIdealSet K d n) : PartitionBox d n := by
  classical
  let cells : Finset (Fin d → ℕ) :=
    (MultidimYoungDiagram.volumeBoundBox d n).filter fun α ↦
      monomial (Finsupp.equivFunOnFinite.symm α) (1 : K) ∉ I.1
  have hlower : IsLowerSet (cells : Set (Fin d → ℕ)) := by
    intro α β hβα hα
    rw [Finset.mem_coe, Finset.mem_filter, MultidimYoungDiagram.mem_volumeBoundBox] at hα ⊢
    refine ⟨fun j ↦ (hβα j).trans_lt (hα.1 j), fun hβmem ↦ hα.2 ?_⟩
    exact monomial_one_mem_of_le (fun k ↦ hβα k) hβmem
  let P : MultidimYoungDiagram d := ⟨cells, hlower⟩
  have hmin : P.HasMinBoxSide n := by
    obtain ⟨_, _, j₀, hj₀⟩ := (mem_artinianMonomialIdealSet_iff hn).mp I.2
    rw [MultidimYoungDiagram.hasMinBoxSide_iff, MultidimYoungDiagram.fitsInBox_iff]
    refine ⟨fun α hα j ↦ (MultidimYoungDiagram.mem_volumeBoundBox.mp
        (Finset.mem_filter.mp hα).1) j, fun _ ↦ ?_⟩
    let γ : Fin d → ℕ := Function.update (0 : Fin d → ℕ) j₀ (n - 1)
    have hγ_eq : Finsupp.equivFunOnFinite.symm γ = Finsupp.single j₀ (n - 1) := by
      ext k
      by_cases hkj : k = j₀
      · subst hkj; simp [γ]
      · simp [γ, hkj, Finsupp.single_eq_of_ne hkj]
    have hγ_not : monomial (Finsupp.equivFunOnFinite.symm γ) (1 : K) ∉ I.1 := by
      intro hmem
      rw [hγ_eq] at hmem
      have hle : Finsupp.single j₀ (n - 1) ≤ Finsupp.single j₀ n :=
        Finsupp.single_mono (Nat.sub_le n 1)
      have heq := hj₀.eq_of_le (mem_monomialUpperSet_iff.mpr hmem) hle
      have hval := DFunLike.congr_fun heq j₀
      simp only [Finsupp.single_eq_same] at hval
      omega
    have hγ_box : γ ∈ MultidimYoungDiagram.volumeBoundBox d n := by
      rw [MultidimYoungDiagram.mem_volumeBoundBox]
      intro k
      by_cases hkj : k = j₀
      · subst hkj; simp [γ]; omega
      · simp [γ, hkj]; omega
    refine ⟨γ, Finset.mem_filter.mpr ⟨hγ_box, hγ_not⟩, j₀, by simp [γ]⟩
  exact ⟨P, mem_partitionSet_iff.mpr hmin⟩

/-- Cell membership in `idealToPartition hn I`: $\alpha \in \varphi(I)$ if and only if
$\mathbf{x}^\alpha \notin I$. -/
@[simp, grind =]
theorem mem_idealToPartition_iff {d n : ℕ} (hn : 0 < n) {K : Type*} [Field K]
    (I : artinianMonomialIdealSet K d n) (α : Fin d → ℕ) :
    α ∈ (idealToPartition hn I).1 ↔
      monomial (Finsupp.equivFunOnFinite.symm α) (1 : K) ∉ I.1 := by
  classical
  obtain ⟨_, hpow, _⟩ := (mem_artinianMonomialIdealSet_iff hn).mp I.2
  rw [idealToPartition]
  change α ∈ (MultidimYoungDiagram.volumeBoundBox d n).filter
    (fun β ↦ monomial (Finsupp.equivFunOnFinite.symm β) (1 : K) ∉ I.1) ↔ _
  rw [Finset.mem_filter, MultidimYoungDiagram.mem_volumeBoundBox, and_iff_right_iff_imp]
  intro hnot j
  by_contra hge
  push Not at hge
  have hle : Finsupp.single j n ≤ Finsupp.equivFunOnFinite.symm α :=
    Finsupp.single_le_iff.mpr hge
  have hmem : monomial (Finsupp.single j n) (1 : K) ∈ I.1 := by
    rw [← X_pow_eq_monomial]
    exact hpow j
  exact hnot (monomial_one_mem_of_le hle hmem)

/-- **Proposition 4.2** (`arXiv:2302.02505v1`, Section 4): the Artinian monomial ideal
$\varphi^{-1}(P) = \langle \mathbf{x}^\alpha \mid \alpha \notin P \rangle \in \mathcal{A}_d(n)$
associated to a partition $P \in \mathcal{P}_d(n)$. -/
noncomputable def partitionToIdeal {d n : ℕ} (hn : 0 < n) (K : Type*) [Field K]
    (P : PartitionBox d n) : artinianMonomialIdealSet K d n := by
  let U : UpperSet (Fin d →₀ ℕ) :=
    ⟨{α : Fin d →₀ ℕ | (α : Fin d → ℕ) ∉ P.1},
      fun α β hαβ hα hβ ↦ hα (P.1.mem_of_le hαβ hβ)⟩
  let I : Ideal (MvPolynomial (Fin d) K) := idealOfUpperSet K U
  have hI_mem : I ∈ artinianMonomialIdealSet K d n := by
    rw [mem_artinianMonomialIdealSet_iff hn]
    have hPmin := MultidimYoungDiagram.hasMinBoxSide_iff.mp (mem_partitionSet_iff.mp P.2)
    have hPbox : ∀ α ∈ P.1, ∀ j : Fin d, α j < n :=
      MultidimYoungDiagram.fitsInBox_iff.mp hPmin.1
    refine ⟨isMonomialIdeal_idealOfUpperSet K U, fun j ↦ ?_, ?_⟩
    · rw [X_pow_eq_monomial, ← mem_monomialUpperSet_iff, monomialUpperSet_idealOfUpperSet]
      intro hmem
      have hlt := hPbox (Finsupp.single j n : Fin d → ℕ) hmem j
      simp at hlt
    · obtain ⟨γ, hγP, j₀, hj₀⟩ := hPmin.2 hn
      refine ⟨j₀, ?_⟩
      rw [mem_minimalMonomialExponents_iff, monomialUpperSet_idealOfUpperSet]
      refine ⟨fun hmem ↦ ?_, fun β hβ hle ↦ ?_⟩
      · have hlt := hPbox (Finsupp.single j₀ n : Fin d → ℕ) hmem j₀
        simp at hlt
      · have hzero : ∀ i : Fin d, i ≠ j₀ → β i = 0 := fun i hi ↦
          Nat.eq_zero_of_le_zero ((hle i).trans (by rw [Finsupp.single_eq_of_ne hi]))
        have hbn : n ≤ β j₀ := by
          by_contra hlt
          push Not at hlt
          have hβleγ : (β : Fin d → ℕ) ≤ γ := fun i ↦ by
            by_cases hij : i = j₀
            · rw [hij, hj₀]
              exact Nat.le_pred_of_lt hlt
            · rw [hzero i hij]; exact Nat.zero_le _
          exact hβ (P.1.mem_of_le hβleγ hγP)
        intro i
        by_cases hij : i = j₀
        · subst hij; simpa using hbn
        · rw [Finsupp.single_eq_of_ne hij]; exact Nat.zero_le _
  exact ⟨I, hI_mem⟩

/-- Monomial membership in `partitionToIdeal hn K P`: $\mathbf{x}^\alpha \in \varphi^{-1}(P)$
if and only if $\alpha \notin P$. -/
@[simp, grind =]
theorem mem_partitionToIdeal_iff {d n : ℕ} (hn : 0 < n) (K : Type*) [Field K]
    (P : PartitionBox d n) (α : Fin d →₀ ℕ) :
    monomial α (1 : K) ∈ (partitionToIdeal hn K P).1 ↔ (α : Fin d → ℕ) ∉ P.1 := by
  rw [← mem_monomialUpperSet_iff]
  change α ∈ monomialUpperSet (idealOfUpperSet K _) ↔ _
  rw [monomialUpperSet_idealOfUpperSet]
  rfl

/-- The canonical complement bijection $\varphi : \mathcal{A}_d(n) \simeq \mathcal{P}_d(n)$
(`arXiv:2302.02505v1`, Section 4) between Artinian monomial ideals of pure-power degree $n$ and
$d$-dimensional partitions of minimal bounding-box side length $n$. -/
noncomputable def artinianIdealEquivPartition (K : Type*) [Field K] {d n : ℕ} (hn : 0 < n) :
    artinianMonomialIdealSet K d n ≃ PartitionBox d n where
  toFun := idealToPartition hn
  invFun := partitionToIdeal hn K
  left_inv I := by
    refine Subtype.ext ?_
    have hM₁ : IsMonomialIdeal (partitionToIdeal hn K (idealToPartition hn I)).1 :=
      (partitionToIdeal hn K (idealToPartition hn I)).2.1
    have hM₂ : IsMonomialIdeal I.1 := I.2.1
    refine (hM₁.ext_iff hM₂).mpr fun α ↦ ?_
    rw [mem_partitionToIdeal_iff, mem_idealToPartition_iff]
    have hsymm : Finsupp.equivFunOnFinite.symm (α : Fin d → ℕ) = α :=
      Finsupp.equivFunOnFinite.symm_apply_apply α
    rw [hsymm, Classical.not_not]
  right_inv P := by
    refine Subtype.ext (MultidimYoungDiagram.ext (Finset.ext fun α ↦ ?_))
    rw [MultidimYoungDiagram.mem_cells, MultidimYoungDiagram.mem_cells,
      mem_idealToPartition_iff, mem_partitionToIdeal_iff]
    have hcoe : (Finsupp.equivFunOnFinite.symm α : Fin d → ℕ) = α := rfl
    rw [hcoe, Classical.not_not]

/-- Forward evaluation of `artinianIdealEquivPartition`. -/
@[simp]
theorem artinianIdealEquivPartition_apply (K : Type*) [Field K] {d n : ℕ} (hn : 0 < n)
    (I : artinianMonomialIdealSet K d n) :
    artinianIdealEquivPartition K hn I = idealToPartition hn I := by
  rfl

/-- Inverse evaluation of `artinianIdealEquivPartition`. -/
@[simp]
theorem artinianIdealEquivPartition_symm_apply (K : Type*) [Field K] {d n : ℕ} (hn : 0 < n)
    (P : PartitionBox d n) :
    (artinianIdealEquivPartition K hn).symm P = partitionToIdeal hn K P := by
  rfl

/-- **Proposition 4.5** (`arXiv:2302.02505v1`, Section 4): an Artinian monomial ideal
$I \in \mathcal{A}_d(n)$ is descending strongly stable if and only if its complement partition
$\varphi(I)$ is strongly stable. -/
theorem isDescStronglyStable_iff_idealToPartition {d n : ℕ} (hn : 0 < n) {K : Type*} [Field K]
    (I : artinianMonomialIdealSet K d n) :
    IsDescStronglyStable I.1 ↔ (idealToPartition hn I).1.IsStronglyStable := by
  rw [isDescStronglyStable_iff, MultidimYoungDiagram.isStronglyStable_iff_notMem_exchange]
  refine ⟨fun ⟨_, hexch⟩ β hβ i j hij hβj ↦ ?_, fun hstep ↦ ⟨I.2.1, fun α i j hij hαj hmem ↦ ?_⟩⟩
  · rw [mem_idealToPartition_iff, Classical.not_not] at hβ ⊢
    rw [equivFunOnFinite_symm_update_exchange β hij]
    exact hexch (Finsupp.equivFunOnFinite.symm β) i j hij hβj hβ
  · have hnot : (α : Fin d → ℕ) ∉ (idealToPartition hn I).1 := by
      rw [mem_idealToPartition_iff, Classical.not_not]
      have hsymm : Finsupp.equivFunOnFinite.symm (α : Fin d → ℕ) = α :=
        Finsupp.equivFunOnFinite.symm_apply_apply α
      rwa [hsymm]
    have hres := hstep (α : Fin d → ℕ) hnot hij hαj
    rw [mem_idealToPartition_iff, Classical.not_not,
      equivFunOnFinite_symm_update_exchange (α : Fin d → ℕ) hij] at hres
    have hsymm : Finsupp.equivFunOnFinite.symm (α : Fin d → ℕ) = α :=
      Finsupp.equivFunOnFinite.symm_apply_apply α
    rwa [hsymm] at hres

/-- Restricted bijection $\varphi|_{\mathcal{B}_d(n)} : \mathcal{B}_d(n) \simeq
\tilde{\mathcal{B}}_d(n)$ (`arXiv:2302.02505v1`, Section 4) between Artinian descending strongly
stable ideals and strongly stable partitions with minimal bounding-box side length $n$. -/
noncomputable def stronglyStableIdealEquivPartition (K : Type*) [Field K] {d n : ℕ}
    (hn : 0 < n) :
    stronglyStableIdealSet K d n ≃ StronglyStablePartitionBox d n where
  toFun I :=
    ⟨(idealToPartition hn ⟨I.1, I.2.1⟩).1,
      (idealToPartition hn ⟨I.1, I.2.1⟩).2,
      (isDescStronglyStable_iff_idealToPartition hn ⟨I.1, I.2.1⟩).mp I.2.2⟩
  invFun P :=
    ⟨(partitionToIdeal hn K ⟨P.1, P.2.1⟩).1,
      (partitionToIdeal hn K ⟨P.1, P.2.1⟩).2,
      (isDescStronglyStable_iff_idealToPartition hn (partitionToIdeal hn K ⟨P.1, P.2.1⟩)).mpr
        (by
          have hrt :
              idealToPartition hn (partitionToIdeal hn K ⟨P.1, P.2.1⟩) = ⟨P.1, P.2.1⟩ :=
            (artinianIdealEquivPartition K hn).apply_symm_apply ⟨P.1, P.2.1⟩
          rw [hrt]
          exact P.2.2)⟩
  left_inv I := Subtype.ext <| by
    simpa only [artinianIdealEquivPartition_apply, artinianIdealEquivPartition_symm_apply] using
      congrArg Subtype.val ((artinianIdealEquivPartition K hn).symm_apply_apply ⟨I.1, I.2.1⟩)
  right_inv P := Subtype.ext <| by
    simpa only [artinianIdealEquivPartition_apply, artinianIdealEquivPartition_symm_apply] using
      congrArg Subtype.val ((artinianIdealEquivPartition K hn).apply_symm_apply ⟨P.1, P.2.1⟩)

/-- Underlying diagram of `stronglyStableIdealEquivPartition K hn I`. -/
@[simp]
theorem stronglyStableIdealEquivPartition_coe_apply (K : Type*) [Field K] {d n : ℕ}
    (hn : 0 < n) (I : stronglyStableIdealSet K d n) :
    (stronglyStableIdealEquivPartition K hn I).1 = (idealToPartition hn ⟨I.1, I.2.1⟩).1 := by
  rfl

/-- Underlying ideal of `(stronglyStableIdealEquivPartition K hn).symm P`. -/
@[simp]
theorem stronglyStableIdealEquivPartition_coe_symm_apply (K : Type*) [Field K] {d n : ℕ}
    (hn : 0 < n) (P : StronglyStablePartitionBox d n) :
    ((stronglyStableIdealEquivPartition K hn).symm P).1 =
      (partitionToIdeal hn K ⟨P.1, P.2.1⟩).1 := by
  rfl

/-- Arm-length boundary witness for the proof of Proposition 4.5 (`arXiv:2302.02505v1`,
line 420): for $I = (X_0, X_1) \in \mathcal{B}_2(1)$ and the minimal generator
$\alpha = e_1 \in G(I)$, the cell $\tilde{\alpha} = \alpha - e_1 = 0 \in \varphi(I)$ has
$1$-st arm length `armLength 0 1 = 0` rather than `1`. -/
theorem prop4_5_proof_armLength_counterexample :
    ∃ I : artinianMonomialIdealSet ℚ 2 1,
      IsDescStronglyStable I.1 ∧
      Finsupp.single (1 : Fin 2) 1 ∈ minimalMonomialExponents I.1 ∧
      (0 : Fin 2 → ℕ) ∈ (idealToPartition (by decide : 0 < 1) I).1 ∧
      (idealToPartition (by decide : 0 < 1) I).1.armLength 0 1 = 0 := by
  let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
    Ideal.span ({X (0 : Fin 2), X (1 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ))
  have hspan : I = Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
      {Finsupp.single 0 1, Finsupp.single 1 1}) := by
    dsimp only [I]
    congr 1
    ext p
    rw [X, X]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr rfl, rfl⟩
    · rintro ⟨_, (rfl | rfl), rfl⟩ <;> simp
  have hmem_iff : ∀ α : Fin 2 →₀ ℕ, monomial α (1 : ℚ) ∈ I ↔ 1 ≤ α 0 ∨ 1 ≤ α 1 := fun α ↦ by
    classical
    rw [hspan, mem_ideal_span_monomial_image, support_monomial, ite_eq_right one_ne_zero]
    simp only [Finset.mem_singleton, forall_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_or_imp, exists_eq_left, Finsupp.single_le_iff]
  have hM : IsMonomialIdeal I := hspan ▸ isMonomialIdeal_span_monomial_image _
  have h1min : Finsupp.single (1 : Fin 2) 1 ∈ minimalMonomialExponents I := by
    rw [mem_minimalMonomialExponents_iff]
    refine ⟨?_, fun β hβ hle ↦ ?_⟩
    · dsimp only
      rw [mem_monomialUpperSet_iff, hmem_iff]
      simp
    · dsimp only at hβ
      rw [mem_monomialUpperSet_iff, hmem_iff] at hβ
      have h0 : β 0 = 0 := Nat.eq_zero_of_le_zero (by simpa using hle 0)
      have h1 : 1 ≤ β 1 := by omega
      intro k
      fin_cases k
      · simp
      · simpa using h1
  have hArt : I ∈ artinianMonomialIdealSet ℚ 2 1 := by
    rw [mem_artinianMonomialIdealSet_iff (by decide : 0 < 1)]
    refine ⟨hM, fun j ↦ ?_, ⟨1, h1min⟩⟩
    fin_cases j <;> (rw [pow_one, X, hmem_iff]; simp)
  have hss : IsDescStronglyStable I := by
    refine ⟨hM, fun α i j hij hαj hmem ↦ ?_⟩
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi hj
    rw [hmem_iff] at hmem ⊢
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, Nat.sub_zero]
    omega
  refine ⟨⟨I, hArt⟩, hss, h1min, ?_, ?_⟩
  · rw [mem_idealToPartition_iff, hmem_iff]
    simp
  · have h0mem : (0 : Fin 2 → ℕ) ∈
        (idealToPartition (by decide : 0 < 1) ⟨I, hArt⟩).1 := by
      rw [mem_idealToPartition_iff, hmem_iff]
      simp
    rw [MultidimYoungDiagram.armLength_eq_iff h0mem 1]
    refine ⟨by simpa using h0mem, ?_⟩
    rw [mem_idealToPartition_iff, Classical.not_not, hmem_iff]
    simp

/-- **Proposition 4.6** (`arXiv:2302.02505v1`, Section 4): an Artinian monomial ideal
$I \in \mathcal{A}_d(n)$ is symmetric if and only if its complement partition $\varphi(I)$ is
totally symmetric. -/
theorem isSymmetricIdeal_iff_idealToPartition {d n : ℕ} (hn : 0 < n) {K : Type*} [Field K]
    (I : artinianMonomialIdealSet K d n) :
    IsSymmetricIdeal I.1 ↔ (idealToPartition hn I).1.IsTotallySymmetric := by
  rw [MultidimYoungDiagram.isTotallySymmetric_iff]
  constructor
  · intro hsym σ α hα
    rw [mem_idealToPartition_iff] at hα ⊢
    intro hmem
    have hmap : Finsupp.equivFunOnFinite.symm (α ∘ ⇑σ⁻¹) =
        (Finsupp.equivFunOnFinite.symm α).mapDomain (σ : Fin d → Fin d) := by
      ext k
      rw [equivFunOnFinite_symm_apply, Finsupp.mapDomain_equiv_apply]
      rfl
    rw [hmap, ← rename_monomial] at hmem
    exact hα ((hsym.mem_iff σ).mp hmem)
  · intro hts
    have hM : IsMonomialIdeal I.1 := I.2.1
    intro σ
    have hM_map : IsMonomialIdeal (Ideal.map (rename (R := K) σ).toRingHom I.1) :=
      hM.map_rename_equiv σ
    refine (hM_map.ext_iff hM).mpr fun β ↦ ?_
    rw [mem_map_rename_equiv_iff σ, rename_monomial]
    have hiff : ∀ γ : Fin d →₀ ℕ,
        monomial γ (1 : K) ∈ I.1 ↔ (γ : Fin d → ℕ) ∉ (idealToPartition hn I).1 := fun γ ↦ by
      rw [mem_idealToPartition_iff, Classical.not_not]
      have hsymm : Finsupp.equivFunOnFinite.symm (γ : Fin d → ℕ) = γ :=
        Finsupp.equivFunOnFinite.symm_apply_apply γ
      rw [hsymm]
    rw [hiff, hiff, not_iff_not]
    have hcomp : ((β.mapDomain (σ.symm : Fin d → Fin d)) : Fin d → ℕ) = (β : Fin d → ℕ) ∘ ⇑σ := by
      ext k
      change (β.mapDomain (σ.symm : Equiv.Perm (Fin d))) k = β (σ k)
      rw [Finsupp.mapDomain_equiv_apply]
      simp
    rw [hcomp]
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
    · have hback := hts σ ((β : Fin d → ℕ) ∘ ⇑σ) hmem
      have hid : ((β : Fin d → ℕ) ∘ ⇑σ) ∘ ⇑σ⁻¹ = (β : Fin d → ℕ) := funext fun k ↦ by simp
      rwa [hid] at hback
    · have hfwd := hts σ⁻¹ (β : Fin d → ℕ) hmem
      have hid : (β : Fin d → ℕ) ∘ ⇑(σ⁻¹)⁻¹ = (β : Fin d → ℕ) ∘ ⇑σ := funext fun k ↦ by simp
      rwa [hid] at hfwd

/-- Restricted bijection $\varphi|_{\mathcal{T}_d(n)} : \mathcal{T}_d(n) \simeq
\tilde{\mathcal{T}}_d(n)$ (`arXiv:2302.02505v1`, Section 4) between Artinian symmetric monomial
ideals and totally symmetric partitions with minimal bounding-box side length $n$. -/
noncomputable def symmetricIdealEquivPartition (K : Type*) [Field K] {d n : ℕ} (hn : 0 < n) :
    symmetricIdealSet K d n ≃ TotallySymmetricPartitionBox d n where
  toFun I :=
    ⟨(idealToPartition hn ⟨I.1, I.2.1⟩).1,
      (idealToPartition hn ⟨I.1, I.2.1⟩).2,
      (isSymmetricIdeal_iff_idealToPartition hn ⟨I.1, I.2.1⟩).mp I.2.2⟩
  invFun P :=
    ⟨(partitionToIdeal hn K ⟨P.1, P.2.1⟩).1,
      (partitionToIdeal hn K ⟨P.1, P.2.1⟩).2,
      (isSymmetricIdeal_iff_idealToPartition hn (partitionToIdeal hn K ⟨P.1, P.2.1⟩)).mpr
        (by
          have hrt :
              idealToPartition hn (partitionToIdeal hn K ⟨P.1, P.2.1⟩) = ⟨P.1, P.2.1⟩ :=
            (artinianIdealEquivPartition K hn).apply_symm_apply ⟨P.1, P.2.1⟩
          rw [hrt]
          exact P.2.2)⟩
  left_inv I := Subtype.ext <| by
    simpa only [artinianIdealEquivPartition_apply, artinianIdealEquivPartition_symm_apply] using
      congrArg Subtype.val ((artinianIdealEquivPartition K hn).symm_apply_apply ⟨I.1, I.2.1⟩)
  right_inv P := Subtype.ext <| by
    simpa only [artinianIdealEquivPartition_apply, artinianIdealEquivPartition_symm_apply] using
      congrArg Subtype.val ((artinianIdealEquivPartition K hn).apply_symm_apply ⟨P.1, P.2.1⟩)

/-- Underlying diagram of `symmetricIdealEquivPartition K hn I`. -/
@[simp]
theorem symmetricIdealEquivPartition_coe_apply (K : Type*) [Field K] {d n : ℕ} (hn : 0 < n)
    (I : symmetricIdealSet K d n) :
    (symmetricIdealEquivPartition K hn I).1 = (idealToPartition hn ⟨I.1, I.2.1⟩).1 := by
  rfl

/-- Underlying ideal of `(symmetricIdealEquivPartition K hn).symm P`. -/
@[simp]
theorem symmetricIdealEquivPartition_coe_symm_apply (K : Type*) [Field K] {d n : ℕ} (hn : 0 < n)
    (P : TotallySymmetricPartitionBox d n) :
    ((symmetricIdealEquivPartition K hn).symm P).1 = (partitionToIdeal hn K ⟨P.1, P.2.1⟩).1 := by
  rfl

end Section4Bijection

end Papers.arxiv_2302_02505
