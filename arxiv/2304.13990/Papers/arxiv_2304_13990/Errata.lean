module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Sadegh Gholami, Yousef Zamani,
   "Cartesian symmetry classes associated with certain subgroups of S_m", arXiv:2304.13990,
   https://arxiv.org/abs/2304.13990. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Papers.arxiv_2304_13990.CyclicGroups
public import Papers.arxiv_2304_13990.Decomposition

/-!
# Formalization Notes Counterexample for Direct-Product Cyclic Subgroups

Concrete counterexample on canonical carriers for the dimension formula in Section 3
(`Cartesian_Symmetry_Classes_1402_09_10.tex`, lines 413–418) of Gholami and Zamani
(`arXiv:2304.13990v2`).

## Main declarations

- `counterexampleSigma1`, `counterexampleSigma2`, `counterexampleSubgroup`: disjoint $2$-cycles
  $(0\ 1)$ and $(2\ 3)$ in `Equiv.Perm (Fin 4)` and $G = \langle (0\ 1) \rangle \sqcup
  \langle (2\ 3) \rangle \cong C_2 \times C_2$.
- `counterexampleSubgroup_isKleinFour`: proof that $G$ is a Klein four-group (`IsKleinFour G`).
- `finrank_cartesianSymmetryClass_counterexample`: proof that for $V = \mathbb{C}^2$ and
  $\chi = 1_G$, $\dim V^{1_G}(G) = 4$.
- `theorem_3_3_printed_formula_discrepancy`: proof that the printed expression evaluates to
  $2 \ne 4$, whereas restoring the outer sum $\sum_{j=1}^k$ gives $4$.

## Source correspondence

- Section 3 (`Cartesian_Symmetry_Classes_1402_09_10.tex`, lines 413–440): third theorem of
  Section 3 (stated at lines 413–418; proof at lines 420–440).

## Formalization note

- **Section 3, third theorem (`Cartesian_Symmetry_Classes_1402_09_10.tex`, lines 413–418,
  `arXiv:2304.13990v2`)**: In the transition from line 436 to line 437 of the proof and in the
  displayed theorem statement (line 416), the outer summation $\sum_{j=1}^k$ over the $k$
  nontrivial orbits was omitted, leaving a single product
  $\prod_{\ell \ne j} \frac{1}{m_\ell} \sum_{d \mid m_\ell} c_{m_\ell / d}(q_\ell)$ (with free
  index $j$) in place of $\sum_{j=1}^k \prod_{\ell \ne j} \frac{1}{m_\ell}
  \sum_{d \mid m_\ell} c_{m_\ell / d}(q_\ell)$. For $m = 4$, $k = 2$, $\sigma_1 = (0\ 1)$,
  $\sigma_2 = (2\ 3)$, $G = \langle \sigma_1 \rangle \langle \sigma_2 \rangle \cong C_2 \times C_2$,
  $V = \mathbb{C}^2$, and $\lambda = 1_G$, all hypotheses hold, the printed expression gives $2$
  for every choice of $j$, and the true dimension is $4$.
-/

@[expose] public section

namespace Papers.arxiv_2304_13990

open scoped InnerProductSpace BigOperators

noncomputable section

/-- First disjoint transposition $\sigma_1 = (0\ 1) \in S_4$ of order $m_1 = 2$. -/
def counterexampleSigma1 : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 1

/-- Second disjoint transposition $\sigma_2 = (2\ 3) \in S_4$ of order $m_2 = 2$. -/
def counterexampleSigma2 : Equiv.Perm (Fin 4) :=
  Equiv.swap (2 : Fin 4) 3

/-- Direct-product subgroup $G = \langle \sigma_1 \rangle \sqcup \langle \sigma_2 \rangle \le S_4$
isomorphic to $C_2 \times C_2$. -/
def counterexampleSubgroup : Subgroup (Equiv.Perm (Fin 4)) :=
  Subgroup.zpowers counterexampleSigma1 ⊔ Subgroup.zpowers counterexampleSigma2

/-- Standard orthonormal basis of the ambient space $V = \mathbb{C}^2$ (`dim V = 2`). -/
def counterexampleBasis : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
  EuclideanSpace.basisFun (Fin 2) ℂ

/-- Fintype instance on the finite permutation subgroup $G \le S_4$. -/
local instance instFintypeCounterexampleSubgroup : Fintype counterexampleSubgroup :=
  Fintype.ofFinite counterexampleSubgroup

/-- $\sigma_1 = (0\ 1)$ is a cycle in $S_4$ of order $m_1 = 2$. -/
theorem counterexampleSigma1_isCycle_and_orderOf :
    counterexampleSigma1.IsCycle ∧ orderOf counterexampleSigma1 = 2 := by
  refine ⟨Equiv.Perm.isCycle_swap (by decide), ?_⟩
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm hpos ↦ ?_⟩
  interval_cases m
  decide

/-- $\sigma_2 = (2\ 3)$ is a cycle in $S_4$ of order $m_2 = 2$. -/
theorem counterexampleSigma2_isCycle_and_orderOf :
    counterexampleSigma2.IsCycle ∧ orderOf counterexampleSigma2 = 2 := by
  refine ⟨Equiv.Perm.isCycle_swap (by decide), ?_⟩
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm hpos ↦ ?_⟩
  interval_cases m
  decide

/-- $\sigma_1 = (0\ 1)$ and $\sigma_2 = (2\ 3)$ have disjoint supports in $\mathrm{Fin}\ 4$. -/
theorem counterexampleSigma_disjoint : counterexampleSigma1.Disjoint counterexampleSigma2 := by
  intro x
  fin_cases x <;> decide

private def fourGroupSubgroup : Subgroup (Equiv.Perm (Fin 4)) where
  carrier :=
    {1, counterexampleSigma1, counterexampleSigma2, counterexampleSigma1 * counterexampleSigma2}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (Or.inl (by decide)))
      | exact Or.inr (Or.inr (Or.inr (by decide)))
  inv_mem' {a} ha := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inr (Or.inl (by decide)))
    · exact Or.inr (Or.inr (Or.inr (by decide)))

private lemma mem_counterexampleSubgroup_iff (g : Equiv.Perm (Fin 4)) :
    g ∈ counterexampleSubgroup ↔
      g = 1 ∨ g = counterexampleSigma1 ∨ g = counterexampleSigma2 ∨
        g = counterexampleSigma1 * counterexampleSigma2 := by
  have heq : counterexampleSubgroup = fourGroupSubgroup := by
    apply le_antisymm
    · exact sup_le (Subgroup.zpowers_le.mpr (Or.inr (Or.inl rfl)))
        (Subgroup.zpowers_le.mpr (Or.inr (Or.inr (Or.inl rfl))))
    · rintro x (rfl | rfl | rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
      · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
      · exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
          (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  rw [heq]
  rfl

/-- The subgroup $G = \langle (0\ 1) \rangle \sqcup \langle (2\ 3) \rangle$ is a Klein
four-group ($G \cong C_2 \times C_2$ of order $4$). -/
theorem counterexampleSubgroup_isKleinFour : IsKleinFour counterexampleSubgroup where
  card_four := by
    rw [Nat.card_eq_fintype_card]
    let s : Finset (Equiv.Perm (Fin 4)) :=
      {1, counterexampleSigma1, counterexampleSigma2, counterexampleSigma1 * counterexampleSigma2}
    have hcard_s : s.card = 4 := by
      rw [Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
        Finset.card_insert_of_notMem (by decide), Finset.card_singleton]
    have heq : (Finset.univ : Finset counterexampleSubgroup).image Subtype.val = s := by
      ext g
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_prop,
        exists_eq_right, mem_counterexampleSubgroup_iff, s, Finset.mem_insert,
        Finset.mem_singleton]
    have hinj := Finset.card_image_of_injective
      (Finset.univ : Finset counterexampleSubgroup) Subtype.val_injective
    rw [heq, hcard_s, Finset.card_univ] at hinj
    exact hinj.symm
  exponent_two := by
    apply Nat.dvd_antisymm
    · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ ?_
      apply Subtype.ext
      rcases (mem_counterexampleSubgroup_iff g.1).mp g.2 with h | h | h | h <;>
        · rw [sq, Subgroup.coe_mul, OneMemClass.coe_one, h]; decide
    · let g₁ : counterexampleSubgroup :=
        ⟨counterexampleSigma1, Subgroup.mem_sup_left (Subgroup.mem_zpowers _)⟩
      have hord : orderOf g₁ = 2 := by
        rw [← Subgroup.orderOf_coe]
        exact counterexampleSigma1_isCycle_and_orderOf.2
      rw [← hord]
      exact Monoid.order_dvd_exponent g₁

/-- The principal character $1_G$ of $G$ is an irreducible complex character. -/
theorem isIrreducibleCharacter_counterexample_one :
    IsIrreducibleCharacter counterexampleSubgroup (1 : counterexampleSubgroup → ℂ) :=
  IsIrreducibleCharacter.of_monoidHom 1

/-- Orbit index on $\mathrm{Fin}\ 4$: $0$ on $\{0, 1\}$ and $1$ on $\{2, 3\}$. -/
def counterexampleOrbitIndex (x : Fin 4) : Fin 2 :=
  if x.val < 2 then 0 else 1

/-- Elements of $G$ preserve `counterexampleOrbitIndex` on $\mathrm{Fin}\ 4$. -/
theorem counterexampleOrbitIndex_eq_of_mem {g : Equiv.Perm (Fin 4)}
    (hg : g ∈ counterexampleSubgroup) (x : Fin 4) :
    counterexampleOrbitIndex (g x) = counterexampleOrbitIndex x := by
  rcases (mem_counterexampleSubgroup_iff g).mp hg with rfl | rfl | rfl | rfl <;>
    fin_cases x <;> decide

/-- Explicit equivalence between the $G$-orbits on $\mathrm{Fin}\ 4$ and $\mathrm{Fin}\ 2$. -/
def counterexampleOrbitQuotientEquiv :
    MulAction.orbitRel.Quotient counterexampleSubgroup (Fin 4) ≃ Fin 2 where
  toFun := Quotient.lift counterexampleOrbitIndex fun _ b ⟨g, hg⟩ ↦
    ((counterexampleOrbitIndex_eq_of_mem g.2 b).symm.trans
      (congrArg counterexampleOrbitIndex hg)).symm
  invFun i := if i = 0 then Quotient.mk'' 0 else Quotient.mk'' 2
  left_inv q := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    fin_cases x
    · rfl
    · exact Quotient.eq''.mpr ⟨⟨counterexampleSigma1,
        Subgroup.mem_sup_left (Subgroup.mem_zpowers _)⟩, by decide⟩
    · rfl
    · exact Quotient.eq''.mpr ⟨⟨counterexampleSigma2,
        Subgroup.mem_sup_right (Subgroup.mem_zpowers _)⟩, by decide⟩
  right_inv i := by fin_cases i <;> rfl

/-- Fintype instance on the orbit quotient of $\mathrm{Fin}\ 4$ under $G$. -/
local instance instFintypeOrbitQuotientCounterexample :
    Fintype (MulAction.orbitRel.Quotient counterexampleSubgroup (Fin 4)) :=
  Fintype.ofEquiv (Fin 2) counterexampleOrbitQuotientEquiv.symm

/-- For $V = \mathbb{C}^2$, $G = \langle (0\ 1) \rangle \sqcup \langle (2\ 3) \rangle \le S_4$,
and the principal character $\chi = 1_G$, the true dimension is $\dim V^{1_G}(G) = 4$. -/
theorem finrank_cartesianSymmetryClass_counterexample :
    Module.finrank ℂ
      (cartesianSymmetryClass (V := EuclideanSpace ℂ (Fin 2)) counterexampleSubgroup 1) = 4 := by
  have hres := (hasOBasis_and_finrank_of_degree_one counterexampleSubgroup
    isIrreducibleCharacter_counterexample_one rfl counterexampleBasis).2
  have hne : ∀ q : MulAction.orbitRel.Quotient counterexampleSubgroup (Fin 4),
      charInner (MulAction.stabilizer counterexampleSubgroup q.out)
        (fun g : MulAction.stabilizer counterexampleSubgroup q.out ↦
          (1 : counterexampleSubgroup → ℂ) g.1) 1 ≠ 0 := by
    intro q
    have hne_stab : Nonempty {x : counterexampleSubgroup // x • q.out = q.out} :=
      ⟨⟨1, one_smul _ _⟩⟩
    have hcard_ne :
        (Fintype.card (MulAction.stabilizer counterexampleSubgroup q.out) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ hne_stab)
    rw [charInner_one]
    simp
  rw [hres, finrank_euclideanSpace_fin, Fintype.card_congr (Equiv.subtypeUnivEquiv hne),
    Fintype.card_congr counterexampleOrbitQuotientEquiv, Fintype.card_fin]

/-- Two-cycle tuple `![(0 1), (2 3)]` in `Fin 2 → Equiv.Perm (Fin 4)`. -/
def counterexampleCycles : Fin 2 → Equiv.Perm (Fin 4) :=
  ![counterexampleSigma1, counterexampleSigma2]

/-- Divisor sum $\sum_{d \mid N} c_{N/d}(q)$ appearing in the cyclic dimension formulas. -/
def divRamanujanSum (N : ℕ) (q : ℤ) : ℂ :=
  if hN : N = 0 then 0
  else
    have : NeZero N := ⟨hN⟩
    ∑ d : N.divisors,
      have : NeZero (N / d.1) :=
        ⟨Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors d.2))
          (Nat.pos_of_mem_divisors d.2))⟩
      ZMod.ramanujanSum (N / d.1) (q : ZMod (N / d.1))

/-- Counterexample to the printed dimension formula in Section 3 (lines 413–418 of
`Cartesian_Symmetry_Classes_1402_09_10.tex`): for $m = 4$, $k = 2$, $\sigma_1 = (0\ 1)$
($m_1 = 2$), $\sigma_2 = (2\ 3)$ ($m_2 = 2$), $q_1 = q_2 = 0$, and $V = \mathbb{C}^2$,
$G = \bigsqcup_{i=1}^2 \langle \sigma_i \rangle$ and for every free index $j \in \{0, 1\}$, the
single-product Ramanujan-sum term is
$\prod_{\ell \ne j} \frac{1}{m_\ell} \sum_{d \mid m_\ell} c_{m_\ell / d}(0) =
\frac{1}{2}(c_2(0) + c_1(0)) = 1$, so the printed formula evaluates to $2$, whereas
$\dim V^{1_G}(G) = 4$ (and restoring the outer sum $\sum_{j=1}^2$ gives $4$). -/
theorem theorem_3_3_printed_formula_discrepancy :
    let singleProductTerm : Fin 2 → ℂ := fun j ↦
      ∏ ℓ ∈ Finset.univ.erase j,
        ((orderOf (counterexampleCycles ℓ) : ℂ)⁻¹ *
          divRamanujanSum (orderOf (counterexampleCycles ℓ)) 0)
    let printedDim : Fin 2 → ℂ := fun j ↦
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) : ℂ) *
        (((4 - ∑ ℓ : Fin 2, orderOf (counterexampleCycles ℓ) : ℕ) : ℂ) *
          charInner counterexampleSubgroup (1 : counterexampleSubgroup → ℂ) 1 +
            singleProductTerm j)
    let repairedDim : ℂ :=
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) : ℂ) *
        (((4 - ∑ ℓ : Fin 2, orderOf (counterexampleCycles ℓ) : ℕ) : ℂ) *
          charInner counterexampleSubgroup (1 : counterexampleSubgroup → ℂ) 1 +
            ∑ j : Fin 2, singleProductTerm j)
    counterexampleSubgroup = (⨆ i : Fin 2, Subgroup.zpowers (counterexampleCycles i)) ∧
      (∀ j : Fin 2,
        singleProductTerm j = 1 ∧
        printedDim j = 2 ∧
        (Module.finrank ℂ
          (cartesianSymmetryClass
            (V := EuclideanSpace ℂ (Fin 2)) counterexampleSubgroup 1) : ℂ) ≠
          printedDim j) ∧
      repairedDim = 4 := by
  have hsup :
      counterexampleSubgroup = (⨆ i : Fin 2, Subgroup.zpowers (counterexampleCycles i)) := by
    apply le_antisymm
    · exact sup_le (le_iSup (fun i : Fin 2 ↦ Subgroup.zpowers (counterexampleCycles i)) 0)
        (le_iSup (fun i : Fin 2 ↦ Subgroup.zpowers (counterexampleCycles i)) 1)
    · refine iSup_le fun i ↦ ?_
      fin_cases i
      · exact le_sup_left
      · exact le_sup_right
  have hord0 : orderOf (counterexampleCycles 0) = 2 :=
    counterexampleSigma1_isCycle_and_orderOf.2
  have hord1 : orderOf (counterexampleCycles 1) = 2 :=
    counterexampleSigma2_isCycle_and_orderOf.2
  have hdiv2 : divRamanujanSum 2 0 = 2 := by
    have hsum := sum_range_exp_eq_sum_divisors_ramanujanSum 2 0
    simp only [divRamanujanSum, OfNat.ofNat_ne_zero, ↓reduceDIte]
    rw [← hsum, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  have hterm0 :
      (∏ ℓ ∈ Finset.univ.erase (0 : Fin 2),
        ((orderOf (counterexampleCycles ℓ) : ℂ)⁻¹ *
          divRamanujanSum (orderOf (counterexampleCycles ℓ)) 0)) = 1 := by
    rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.prod_singleton, hord1, hdiv2]
    norm_num
  have hterm1 :
      (∏ ℓ ∈ Finset.univ.erase (1 : Fin 2),
        ((orderOf (counterexampleCycles ℓ) : ℂ)⁻¹ *
          divRamanujanSum (orderOf (counterexampleCycles ℓ)) 0)) = 1 := by
    rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.prod_singleton, hord0, hdiv2]
    norm_num
  have hsum_ord : ∑ ℓ : Fin 2, orderOf (counterexampleCycles ℓ) = 4 := by
    rw [Fin.sum_univ_two, hord0, hord1]
  have hdimV : (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) : ℂ) = 2 := by simp
  have htrue : (Module.finrank ℂ
      (cartesianSymmetryClass
        (V := EuclideanSpace ℂ (Fin 2)) counterexampleSubgroup 1) : ℂ) = 4 := by
    exact_mod_cast finrank_cartesianSymmetryClass_counterexample
  have hinner : charInner counterexampleSubgroup (1 : counterexampleSubgroup → ℂ) 1 = 1 := by
    have hne : Nonempty counterexampleSubgroup := ⟨1⟩
    have hcard_ne : (Fintype.card counterexampleSubgroup : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [charInner_one]
    simp
  refine ⟨hsup, fun j ↦ ?_, ?_⟩
  · fin_cases j
    · dsimp only
      simp only [Fin.zero_eta, hterm0, hsum_ord, hdimV, hinner, htrue]
      refine ⟨trivial, by norm_num, by norm_num⟩
    · dsimp only
      simp only [Fin.mk_one, hterm1, hsum_ord, hdimV, hinner, htrue]
      refine ⟨trivial, by norm_num, by norm_num⟩
  · dsimp only
    simp only [Fin.sum_univ_two, hterm0, hterm1, hsum_ord, hdimV, hinner]
    norm_num

end

end Papers.arxiv_2304_13990
