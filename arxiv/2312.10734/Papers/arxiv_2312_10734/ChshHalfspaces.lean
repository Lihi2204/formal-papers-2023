module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selman Ipek, Cihan Okay, "The degenerate
   vertices of the $2$-qubit $\Lambda$-polytope and their update rules", arXiv:2312.10734 (v1),
   https://arxiv.org/abs/2312.10734v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10734.MerminVertices

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boundary Sets $\partial\Omega$, CHSH Halfspaces, and Canonical Named Vertices

This module defines the $72$ CHSH halfspaces and $18$ non-negativity box halfspaces cutting out
$\overline{\mathrm{CL}} \subseteq \mathbb{R}^9$, together with the canonical named expectation
vectors $v, v', w_0..w_3, u_0..u_3 \in \mathbb{R}^9$ and $T_1..T_8 \in \mathbb{R}^{15}$, under
standard Lean axioms.

## Main declarations

- `cncBoundary`, `t2BarBoundary`, `ChshParam`, `chshParamEquiv`, `chshHalfspace`, `halfspaceSlack`,
  `chshHalfspaces`, `nnHalfspace`, `nnHalfspaces`, `barCLHalfspaces`:
  boundary $4$-element subsets $\partial\Omega$, the $72$ CHSH halfspaces $H'_2$, the $18$ box
  halfspaces $H_2 \setminus H'_2$, and their $90$-element union $H_2$.
- `mkNonLocalVec`, `repT1BarVertex`, `canonV`, `canonVPrime`, `wVec`, `w1Printed`, `uWeight`,
  `uVec`, `uVecPrinted`, `mkExpectationVec`, `lambda2RepT`:
  explicit expectation vectors for $v, v', w_0..w_3, u_0..u_3$, and $T_1..T_8$.

## Source correspondence

- `ClassInt-v32.tex` (`arXiv:2312.10734v1`):
  - Section 1 (lines 160–279), Equation (1): representative
    tableaux $T_1, \dots, T_8$ of $\Lambda_2$.
  - Section 2.2 (lines 532–538): $72$ CHSH and $18$ NN inequalities describing
    $\overline{\mathrm{CL}}$.
  - Section 4.1 & 4.3 (lines 812–843, 1101–1392), Equations (18)–(21) (`\label{eq:boundary}`,
    `\label{eq:u0}`–`\label{eq:u3}`): boundary $\partial\Omega$, CHSH halfspaces,
    and canonical vectors $v, v', w_0..w_3, u_0..u_3$.

## Formalization Notes

- Records both the repaired $w_1$ (`wVec 1`) and the printed duplicate tableau (`w1Printed`) from
  Section 4.3, Equation (20b), and both the convex combination
  $u_i = p_i v + (1 - p_i) w_i$ (`uVec`) and the printed expression $p_i v + (p_i - 1) w_i$
  (`uVecPrinted`) from Equation (21).
-/

public section

namespace Papers.arxiv_2312_10734

@[simp] private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
@[simp] private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

/-! ### 1. Boundary $\partial\Omega$, $72$ CHSH Halfspaces, and $18$ NN Box Halfspaces -/

/-- Boundary $\partial\Omega \subseteq \Omega$ of a $\bar T_2$ cnc set $\Omega = I \cup I'$,
consisting of the $4$ nonzero elements of $\Omega$ that commute with exactly $4$ elements of
$\Omega$ (i.e., $\Omega \setminus (I \cap I')$). -/
@[expose] def cncBoundary (Ω : Finset PauliIdx) : Finset PauliIdx :=
  Ω.filter (fun a => a ≠ 0 ∧ (Ω.filter (fun b => symplecticOmega a b = 0)).card = 4)

/-- Membership in `cncBoundary Ω`. -/
@[simp, grind =]
lemma mem_cncBoundary_iff (Ω : Finset PauliIdx) (a : PauliIdx) :
    a ∈ cncBoundary Ω ↔
      a ∈ Ω ∧ a ≠ 0 ∧ (Ω.filter (fun b => symplecticOmega a b = 0)).card = 4 := by
  simp [cncBoundary]

/-- Explicit $4$-element boundary of `t2BarCncOf i j`. -/
@[expose] def t2BarBoundary (i j : Fin 3) : Finset PauliIdx :=
  let r := fin3OtherTwo i
  let c := fin3OtherTwo j
  {(jointNonLocal r.1 c.1).1, (jointNonLocal r.1 c.2).1,
    (jointNonLocal r.2 c.1).1, (jointNonLocal r.2 c.2).1}

/-- `cncBoundary (t2BarCncOf i j)` equals `t2BarBoundary i j` and has cardinality $4$. -/
lemma cncBoundary_t2BarCncOf (i j : Fin 3) :
    cncBoundary (t2BarCncOf i j) = t2BarBoundary i j ∧ (t2BarBoundary i j).card = 4 := by
  have hmem : ∀ (i j : Fin 3) (x : PauliIdx),
      x ∈ cncBoundary (t2BarCncOf i j) ↔ x ∈ t2BarBoundary i j := by decide
  have hcard : ∀ i j : Fin 3, (t2BarBoundary i j).card = 4 := by
    intro r c; fin_cases r <;> fin_cases c <;> decide
  exact ⟨Finset.ext (hmem i j), hcard i j⟩

/-- For $\Omega = I \cup I'$ with $I, I' \in \mathrm{nonLocalMaxIsotropicFinset}$ and
$|I \cap I'| = 2$, `cncBoundary Ω` equals `(I ∪ I') \ (I ∩ I')` and has cardinality $4$. -/
lemma cncBoundary_eq_sdiff_inter {I I' : Finset PauliIdx}
    (hI : I ∈ nonLocalMaxIsotropicFinset) (hI' : I' ∈ nonLocalMaxIsotropicFinset)
    (hinter : (I ∩ I').card = 2) :
    cncBoundary (I ∪ I') = (I ∪ I') \ (I ∩ I') ∧ (cncBoundary (I ∪ I')).card = 4 := by
  obtain ⟨k1, rfl⟩ := (mem_nonLocalMaxIsotropicFinset_iff I).mp hI
  obtain ⟨k2, rfl⟩ := (mem_nonLocalMaxIsotropicFinset_iff I').mp hI'
  have hmem : ∀ k1 k2 : Fin 6, (nonLocalIsoSubspace k1 ∩ nonLocalIsoSubspace k2).card = 2 →
      ∀ x : PauliIdx, x ∈ cncBoundary (nonLocalIsoSubspace k1 ∪ nonLocalIsoSubspace k2) ↔
        x ∈ (nonLocalIsoSubspace k1 ∪ nonLocalIsoSubspace k2) \
          (nonLocalIsoSubspace k1 ∩ nonLocalIsoSubspace k2) := by decide
  have hΩ : nonLocalIsoSubspace k1 ∪ nonLocalIsoSubspace k2 ∈ t2BarCncFinset :=
    (mem_t2BarCncFinset_iff _).mpr ((isT2BarCncSet_iff _).mpr ⟨_, hI, _, hI', hinter, rfl⟩)
  obtain ⟨i, j, hij⟩ := (mem_t2BarCncFinset_iff_exists _).mp hΩ
  refine ⟨Finset.ext (hmem k1 k2 hinter), ?_⟩
  rw [← hij, (cncBoundary_t2BarCncOf i j).1]
  exact (cncBoundary_t2BarCncOf i j).2

/-- Parameter bundle $(\Omega, \gamma)$ indexing the $72$ CHSH inequalities: $\Omega$ is a
$\bar T_2$ cnc set and $\gamma : E \to \mathbb{Z}_2$ is supported on $\partial\Omega$ with
$\sum_{a \in \partial\Omega} \gamma(a) = 1 \pmod 2$. -/
@[ext]
structure ChshParam where
  /-- Underlying $\bar T_2$ cnc set $\Omega$ determining the boundary $\partial\Omega$. -/
  Ω : Finset PauliIdx
  /-- Sign assignment $\gamma : E \to \mathbb{Z}_2$ supported on $\partial\Omega$. -/
  γ : PauliIdx → ZMod 2
  /-- Membership of $\Omega$ in `t2BarCncFinset`. -/
  hΩ : Ω ∈ t2BarCncFinset
  /-- Odd parity condition $\sum_{a \in \partial\Omega} \gamma(a) = 1$ in $\mathbb{Z}_2$. -/
  hodd : ∑ a ∈ cncBoundary Ω, γ a = 1
  /-- Canonical zero-padding outside $\partial\Omega$. -/
  hsupp : ∀ a, a ∉ cncBoundary Ω → γ a = 0

/-- Decidable equality on `ChshParam`. -/
instance instDecidableEqChshParam : DecidableEq ChshParam := fun p q =>
  if h1 : p.Ω = q.Ω then
    if h2 : ∀ a ∈ cncBoundary p.Ω, p.γ a = q.γ a then
      isTrue (ChshParam.ext h1 (funext fun a => by
        by_cases ha : a ∈ cncBoundary p.Ω
        · exact h2 a ha
        · rw [p.hsupp a ha, q.hsupp a (h1 ▸ ha)]))
    else
      isFalse (fun h => h2 fun a _ => congrFun (congrArg ChshParam.γ h) a)
  else
    isFalse (fun h => h1 (congrArg ChshParam.Ω h))

/-- Canonical odd-sum CHSH sign assignment on `cncBoundary (t2BarCncOf i j)` determined by $3$
bits $c \in \mathbb{Z}_2^3$. -/
@[expose] def mkChshGamma (i j : Fin 3) (c : ZMod 2 × ZMod 2 × ZMod 2) (x : PauliIdx) : ZMod 2 :=
  let r := fin3OtherTwo i
  let col := fin3OtherTwo j
  let b1 := (jointNonLocal r.1 col.1).1
  let b2 := (jointNonLocal r.1 col.2).1
  let c2 := (jointNonLocal r.2 col.1).1
  let c1 := (jointNonLocal r.2 col.2).1
  if x = b1 then c.1
  else if x = b2 then c.2.1
  else if x = c2 then c.2.2
  else if x = c1 then c.1 + c.2.1 + c.2.2 + 1
  else 0

private lemma mkChshGamma_spec (i j : Fin 3) (c : ZMod 2 × ZMod 2 × ZMod 2) :
    (∑ a ∈ cncBoundary (t2BarCncOf i j), mkChshGamma i j c a = 1) ∧
      (∀ x, x ∉ cncBoundary (t2BarCncOf i j) → mkChshGamma i j c x = 0) ∧
      mkChshGamma i j c (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).1).1 = c.1 ∧
      mkChshGamma i j c (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).2).1 = c.2.1 ∧
      mkChshGamma i j c (jointNonLocal (fin3OtherTwo i).2 (fin3OtherTwo j).1).1 = c.2.2 := by
  have hsupp : ∀ x, x ∉ cncBoundary (t2BarCncOf i j) → mkChshGamma i j c x = 0 := by
    intro x hx
    rw [(cncBoundary_t2BarCncOf i j).1, t2BarBoundary] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [mkChshGamma, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
  have hdec :
      (∑ a ∈ cncBoundary (t2BarCncOf i j), mkChshGamma i j c a = 1) ∧
      mkChshGamma i j c (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).1).1 = c.1 ∧
      mkChshGamma i j c (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).2).1 = c.2.1 ∧
      mkChshGamma i j c (jointNonLocal (fin3OtherTwo i).2 (fin3OtherTwo j).1).1 = c.2.2 := by
    rcases c with ⟨c1, c2, c3⟩
    fin_cases i <;> fin_cases j <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> decide
  exact ⟨hdec.1, hsupp, hdec.2.1, hdec.2.2.1, hdec.2.2.2⟩

private lemma eq_mkChshGamma_of_odd {i j : Fin 3} {γ : PauliIdx → ZMod 2}
    (hodd : ∑ a ∈ cncBoundary (t2BarCncOf i j), γ a = 1)
    (hsupp : ∀ x, x ∉ cncBoundary (t2BarCncOf i j) → γ x = 0) :
    γ = mkChshGamma i j
      (γ (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).1).1,
       γ (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).2).1,
       γ (jointNonLocal (fin3OtherTwo i).2 (fin3OtherTwo j).1).1) := by
  set b1 := (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).1).1
  set b2 := (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).2).1
  set c2 := (jointNonLocal (fin3OtherTwo i).2 (fin3OtherTwo j).1).1
  set c1 := (jointNonLocal (fin3OtherTwo i).2 (fin3OtherTwo j).2).1
  have hbnd := (cncBoundary_t2BarCncOf i j).1
  have hdist : b1 ≠ b2 ∧ b1 ≠ c2 ∧ b1 ≠ c1 ∧ b2 ≠ c2 ∧ b2 ≠ c1 ∧ c2 ≠ c1 := by
    fin_cases i <;> fin_cases j <;> decide
  have hsum : ∑ a ∈ cncBoundary (t2BarCncOf i j), γ a = γ b1 + γ b2 + γ c2 + γ c1 := by
    rw [hbnd, t2BarBoundary]
    change ∑ a ∈ ({b1, b2, c2, c1} : Finset PauliIdx), γ a = γ b1 + γ b2 + γ c2 + γ c1
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ring
    · simp [hdist.2.2.2.2.2]
    · simp [hdist.2.2.2.1, hdist.2.2.2.2.1]
    · simp [hdist.1, hdist.2.1, hdist.2.2.1]
  have h20 : (2 : ZMod 2) = 0 := rfl
  have hc1 : γ c1 = γ b1 + γ b2 + γ c2 + 1 := by
    rw [hsum] at hodd
    calc γ c1 = (γ b1 + γ b2 + γ c2 + γ c1) + (γ b1 + γ b2 + γ c2) := by ring_nf; simp [h20]
      _ = 1 + (γ b1 + γ b2 + γ c2) := by rw [hodd]
      _ = γ b1 + γ b2 + γ c2 + 1 := by ring
  have hmc1_gen : ∀ g1 g2 g3 : ZMod 2,
      mkChshGamma i j (g1, g2, g3) c1 = g1 + g2 + g3 + 1 := by
    dsimp only [c1]
    fin_cases i <;> fin_cases j <;> decide
  have hmc1 := hmc1_gen (γ b1) (γ b2) (γ c2)
  have hsp := mkChshGamma_spec i j (γ b1, γ b2, γ c2)
  ext x
  by_cases hx : x ∈ cncBoundary (t2BarCncOf i j)
  · rw [hbnd, t2BarBoundary] at hx
    change x ∈ ({b1, b2, c2, c1} : Finset PauliIdx) at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hsp.2.2.1.symm
    · exact hsp.2.2.2.1.symm
    · exact hsp.2.2.2.2.symm
    · exact hc1.trans hmc1.symm
  · exact (hsupp x hx).trans (hsp.2.1 x hx).symm

/-- Explicit bijection between `ChshParam` and
`(Fin 3 × Fin 3) × (ZMod 2 × ZMod 2 × ZMod 2)` ($9 \times 8 = 72$). -/
noncomputable def chshParamEquiv :
    ChshParam ≃ (Fin 3 × Fin 3) × (ZMod 2 × ZMod 2 × ZMod 2) where
  toFun p :=
    have hex : ∃ q : Fin 3 × Fin 3, t2BarCncOf q.1 q.2 = p.Ω := by
      obtain ⟨i, j, hij⟩ := (mem_t2BarCncFinset_iff_exists p.Ω).mp p.hΩ
      exact ⟨(i, j), hij⟩
    let q := Classical.choose hex
    (q,
      (p.γ (jointNonLocal (fin3OtherTwo q.1).1 (fin3OtherTwo q.2).1).1,
       p.γ (jointNonLocal (fin3OtherTwo q.1).1 (fin3OtherTwo q.2).2).1,
       p.γ (jointNonLocal (fin3OtherTwo q.1).2 (fin3OtherTwo q.2).1).1))
  invFun
    | (q, c) =>
      let hsp := mkChshGamma_spec q.1 q.2 c
      ⟨t2BarCncOf q.1 q.2, mkChshGamma q.1 q.2 c,
        (mem_t2BarCncFinset_iff_exists _).mpr ⟨q.1, q.2, rfl⟩, hsp.1, hsp.2.1⟩
  left_inv p := by
    have hex : ∃ q : Fin 3 × Fin 3, t2BarCncOf q.1 q.2 = p.Ω := by
      obtain ⟨i, j, hij⟩ := (mem_t2BarCncFinset_iff_exists p.Ω).mp p.hΩ
      exact ⟨(i, j), hij⟩
    set q := Classical.choose hex
    have hq : t2BarCncOf q.1 q.2 = p.Ω := Classical.choose_spec hex
    refine ChshParam.ext hq ?_
    exact (eq_mkChshGamma_of_odd (hq.symm ▸ p.hodd) (fun x hx => p.hsupp x (hq ▸ hx))).symm
  right_inv
    | (q, c) => by
      have hex : ∃ q' : Fin 3 × Fin 3, t2BarCncOf q'.1 q'.2 = t2BarCncOf q.1 q.2 := ⟨q, rfl⟩
      have hq : Classical.choose hex = q := t2BarCncOf_injective (Classical.choose_spec hex)
      dsimp only
      rw [hq]
      have hsp := mkChshGamma_spec q.1 q.2 c
      rw [hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2]

/-- Underlying $\bar T_2$ cnc set of `chshParamEquiv.symm (q, c)`. -/
@[simp] lemma chshParamEquiv_symm_Ω (q : Fin 3 × Fin 3) (c : ZMod 2 × ZMod 2 × ZMod 2) :
    (chshParamEquiv.symm (q, c)).Ω = t2BarCncOf q.1 q.2 := by
  simp [chshParamEquiv]

/-- Sign assignment of `chshParamEquiv.symm (q, c)`. -/
@[simp] lemma chshParamEquiv_symm_γ (q : Fin 3 × Fin 3) (c : ZMod 2 × ZMod 2 × ZMod 2) :
    (chshParamEquiv.symm (q, c)).γ = mkChshGamma q.1 q.2 c := by
  simp [chshParamEquiv]

/-- Finite enumeration of `ChshParam`. -/
noncomputable instance instFintypeChshParam : Fintype ChshParam :=
  Fintype.ofEquiv _ chshParamEquiv.symm

/-- Cardinality of `ChshParam` is $72$. -/
theorem card_chshParam : Fintype.card ChshParam = 72 := by
  rw [Fintype.card_congr chshParamEquiv]
  decide

/-- CHSH affine halfspace $h_{(\partial\Omega, \gamma)}$ on $\mathbb{R}^9$, encoding
$2 + \sum_{a \in \partial\Omega} (-1)^{\gamma(a)} y_a \ge 0$ via `rhs = -2`. -/
noncomputable def chshHalfspace (p : ChshParam) : Convex.AffineHalfspace ℝ NonLocalVec where
  lin := ∑ a : NonLocalPauli,
    (if a.1 ∈ cncBoundary p.Ω then (-1 : ℝ) ^ (p.γ a.1).val else 0) • LinearMap.proj a
  rhs := -2

/-- Linear functional evaluation of `chshHalfspace p`. -/
@[simp, grind =]
lemma chshHalfspace_lin_apply (p : ChshParam) (y : NonLocalVec) :
    (chshHalfspace p).lin y =
      ∑ a : NonLocalPauli,
        (if a.1 ∈ cncBoundary p.Ω then (-1 : ℝ) ^ (p.γ a.1).val else 0) * y a := by
  rw [chshHalfspace, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a.1 ∈ cncBoundary p.Ω <;> simp [h]

/-- Right-hand side constant of `chshHalfspace p` is `-2`. -/
@[simp, grind =]
lemma chshHalfspace_rhs (p : ChshParam) : (chshHalfspace p).rhs = -2 := by rfl

/-- Homogenized affine evaluation $h \cdot y := h.\mathrm{lin}(y) - h.\mathrm{rhs}$, equal to
$2 + \sum_{a \in \partial\Omega} (-1)^{\gamma(a)} y_a$ for a CHSH halfspace. -/
def halfspaceSlack (h : Convex.AffineHalfspace ℝ NonLocalVec) (y : NonLocalVec) : ℝ :=
  h.lin y - h.rhs

/-- Evaluation of `halfspaceSlack`. -/
@[simp, grind =]
lemma halfspaceSlack_apply (h : Convex.AffineHalfspace ℝ NonLocalVec) (y : NonLocalVec) :
    halfspaceSlack h y = h.lin y - h.rhs := by rfl

/-- Distinct `ChshParam` bundles determine distinct CHSH halfspaces. -/
lemma chshHalfspace_injective : Function.Injective chshHalfspace := by
  have hbnd_nl : ∀ i j : Fin 3, ∀ a ∈ cncBoundary (t2BarCncOf i j), IsNonLocalPauli a := by decide
  have hbnd_sep : ∀ i1 j1 i2 j2 : Fin 3, (i1, j1) ≠ (i2, j2) →
      ∃ a ∈ cncBoundary (t2BarCncOf i1 j1), a ∉ cncBoundary (t2BarCncOf i2 j2) := by decide
  intro p q h
  obtain ⟨ip, jp, hpΩ⟩ := (mem_t2BarCncFinset_iff_exists p.Ω).mp p.hΩ
  obtain ⟨iq, jq, hqΩ⟩ := (mem_t2BarCncFinset_iff_exists q.Ω).mp q.hΩ
  have hlin := congrArg Convex.AffineHalfspace.lin h
  have hcoeff : ∀ a : NonLocalPauli,
      (if a.1 ∈ cncBoundary p.Ω then (-1 : ℝ) ^ (p.γ a.1).val else 0) =
        (if a.1 ∈ cncBoundary q.Ω then (-1 : ℝ) ^ (q.γ a.1).val else 0) := by
    intro a
    have hev := DFunLike.congr_fun hlin (Pi.single a 1)
    simpa [chshHalfspace_lin_apply, Pi.single_apply, mul_ite] using hev
  have hbnd : cncBoundary p.Ω = cncBoundary q.Ω := by
    ext a
    by_cases hanl : IsNonLocalPauli a
    · have hc := hcoeff ⟨a, hanl⟩
      by_cases hp : a ∈ cncBoundary p.Ω <;> by_cases hq : a ∈ cncBoundary q.Ω
      · simp [hp, hq]
      · simp only [hp, hq, ↓reduceIte] at hc
        rcases zmod2_cases (p.γ a) with hg | hg <;> simp [hg] at hc
      · simp only [hp, hq, ↓reduceIte] at hc
        rcases zmod2_cases (q.γ a) with hg | hg <;> simp [hg] at hc
      · simp [hp, hq]
    · exact ⟨fun hm => absurd (hbnd_nl ip jp a (hpΩ.symm ▸ hm)) hanl,
        fun hm => absurd (hbnd_nl iq jq a (hqΩ.symm ▸ hm)) hanl⟩
  have hij : (ip, jp) = (iq, jq) := by
    by_contra hne
    obtain ⟨a, ha1, ha2⟩ := hbnd_sep ip jp iq jq hne
    exact ha2 (hqΩ.symm ▸ hbnd ▸ hpΩ ▸ ha1)
  rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
  have hΩ : p.Ω = q.Ω := hpΩ.symm.trans hqΩ
  refine ChshParam.ext hΩ (funext fun a => ?_)
  by_cases ha : a ∈ cncBoundary p.Ω
  · have hanl := hbnd_nl ip jp a (hpΩ.symm ▸ ha)
    have hc := hcoeff ⟨a, hanl⟩
    have haq : a ∈ cncBoundary q.Ω := hbnd ▸ ha
    simp only [ha, haq, ↓reduceIte] at hc
    exact (neg_one_pow_real_eq_iff _ _).mp hc
  · rw [p.hsupp a ha, q.hsupp a (hbnd ▸ ha)]

/-- Finite set $H'_2$ of all $72$ CHSH halfspaces on $\mathbb{R}^9$. -/
noncomputable def chshHalfspaces : Finset (Convex.AffineHalfspace ℝ NonLocalVec) := by
  classical
  exact Finset.univ.image chshHalfspace

/-- Membership in `chshHalfspaces`. -/
@[simp]
lemma mem_chshHalfspaces_iff (h : Convex.AffineHalfspace ℝ NonLocalVec) :
    h ∈ chshHalfspaces ↔ ∃ p : ChshParam, chshHalfspace p = h := by
  classical
  simp [chshHalfspaces]

/-- Cardinality of `chshHalfspaces` is $72$. -/
theorem card_chshHalfspaces : chshHalfspaces.card = 72 := by
  classical
  rw [chshHalfspaces, Finset.card_image_of_injective _ chshHalfspace_injective,
    Finset.card_univ, card_chshParam]

/-- Non-negativity box halfspace $1 + (-1)^s y_a \ge 0$ on $\mathbb{R}^9$ (`rhs = -1`). -/
noncomputable def nnHalfspace (a : NonLocalPauli) (s : ZMod 2) :
    Convex.AffineHalfspace ℝ NonLocalVec where
  lin := (-1 : ℝ) ^ s.val • LinearMap.proj a
  rhs := -1

/-- Linear functional evaluation of `nnHalfspace a s`. -/
@[simp, grind =]
lemma nnHalfspace_lin_apply (a : NonLocalPauli) (s : ZMod 2) (y : NonLocalVec) :
    (nnHalfspace a s).lin y = (-1 : ℝ) ^ s.val * y a := by
  simp [nnHalfspace]

/-- Right-hand side constant of `nnHalfspace a s` is `-1`. -/
@[simp, grind =]
lemma nnHalfspace_rhs (a : NonLocalPauli) (s : ZMod 2) : (nnHalfspace a s).rhs = -1 := by rfl

/-- Distinct `(a, s)` pairs yield distinct `nnHalfspace` elements. -/
lemma nnHalfspace_injective :
    Function.Injective (fun p : NonLocalPauli × ZMod 2 => nnHalfspace p.1 p.2) := by
  rintro ⟨a1, s1⟩ ⟨a2, s2⟩ h
  have hlin := congrArg Convex.AffineHalfspace.lin h
  by_cases ha : a1 = a2
  · subst ha
    have hev := DFunLike.congr_fun hlin (Pi.single a1 1)
    simp only [nnHalfspace_lin_apply, Pi.single_eq_same, mul_one] at hev
    exact Prod.ext rfl ((neg_one_pow_real_eq_iff s1 s2).mp hev)
  · exfalso
    have hev := DFunLike.congr_fun hlin (Pi.single a1 1)
    simp only [nnHalfspace_lin_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm ha), mul_one,
      mul_zero] at hev
    rcases zmod2_cases s1 with hs | hs <;> simp [hs] at hev

/-- Finite set $H_2 \setminus H'_2$ of all $18$ non-negativity box halfspaces $-1 \le y_a \le 1$. -/
noncomputable def nnHalfspaces : Finset (Convex.AffineHalfspace ℝ NonLocalVec) := by
  classical
  exact Finset.univ.image (fun p : NonLocalPauli × ZMod 2 => nnHalfspace p.1 p.2)

/-- Membership in `nnHalfspaces`. -/
@[simp]
lemma mem_nnHalfspaces_iff (h : Convex.AffineHalfspace ℝ NonLocalVec) :
    h ∈ nnHalfspaces ↔ ∃ a : NonLocalPauli, ∃ s : ZMod 2, nnHalfspace a s = h := by
  classical
  simp [nnHalfspaces, Prod.exists]

/-- Cardinality of `nnHalfspaces` is $18$. -/
theorem card_nnHalfspaces : nnHalfspaces.card = 18 := by
  classical
  rw [nnHalfspaces, Finset.card_image_of_injective _ nnHalfspace_injective,
    Finset.card_univ, Fintype.card_prod, card_nonLocalPauli]
  decide

/-- `chshHalfspaces` and `nnHalfspaces` are disjoint (since `-2 ≠ -1`). -/
lemma disjoint_chshHalfspaces_nnHalfspaces : Disjoint chshHalfspaces nnHalfspaces := by
  classical
  rw [Finset.disjoint_left]
  intro h hh1 hh2
  obtain ⟨p, rfl⟩ := (mem_chshHalfspaces_iff h).mp hh1
  obtain ⟨a, s, heq⟩ := (mem_nnHalfspaces_iff _).mp hh2
  have hrhs := congrArg Convex.AffineHalfspace.rhs heq
  simp at hrhs

/-- Combined $90$-element halfspace family $H_2 = H'_2 \cup H_{\mathrm{NN}}$ cutting out
$\overline{\mathrm{CL}}$. -/
noncomputable def barCLHalfspaces : Finset (Convex.AffineHalfspace ℝ NonLocalVec) := by
  classical
  exact chshHalfspaces ∪ nnHalfspaces

/-- Membership in `barCLHalfspaces`. -/
@[simp]
lemma mem_barCLHalfspaces_iff (h : Convex.AffineHalfspace ℝ NonLocalVec) :
    h ∈ barCLHalfspaces ↔ h ∈ chshHalfspaces ∨ h ∈ nnHalfspaces := by
  classical
  simp [barCLHalfspaces]

/-- Cardinality of `barCLHalfspaces` is $90$. -/
theorem card_barCLHalfspaces : barCLHalfspaces.card = 90 := by
  classical
  rw [barCLHalfspaces, Finset.card_union_of_disjoint disjoint_chshHalfspaces_nnHalfspaces,
    card_chshHalfspaces, card_nnHalfspaces]

/-! ### 2. Canonical Named Vectors $v, v', w_0..w_3, u_0..u_3$, and $T_1..T_8$ -/

/-- Build a `NonLocalVec` from a $3 \times 3$ matrix of non-local Pauli expectations. -/
noncomputable def mkNonLocalVec (m : Fin 3 → Fin 3 → ℝ) : NonLocalVec :=
  fun a => m (nonLocalPauliEquiv a).1 (nonLocalPauliEquiv a).2

/-- Evaluation of `mkNonLocalVec` at `jointNonLocal i j`. -/
@[simp, grind =]
lemma mkNonLocalVec_jointNonLocal (m : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    mkNonLocalVec m (jointNonLocal i j) = m i j := by
  rw [mkNonLocalVec]
  have heq : nonLocalPauliEquiv (jointNonLocal i j) = (i, j) :=
    nonLocalPauliEquiv.apply_symm_apply (i, j)
  rw [heq]

/-- Representative $\bar T_1$ vertex (`XX = XY = XZ = 1`, others `0`). -/
noncomputable def repT1BarVertex : NonLocalVec :=
  mkNonLocalVec ![![1, 1, 1], ![0, 0, 0], ![0, 0, 0]]

/-- Definitional expansion of `repT1BarVertex`. -/
lemma repT1BarVertex_def :
    repT1BarVertex = mkNonLocalVec ![![1, 1, 1], ![0, 0, 0], ![0, 0, 0]] := by rfl

/-- Canonical $\bar T_2$ starting vertex $v$ (`XX = 1, XY = 1, YX = 1, YY = -1, ZZ = 1`). -/
noncomputable def canonV : NonLocalVec :=
  mkNonLocalVec ![![1, 1, 0], ![1, -1, 0], ![0, 0, 1]]

/-- Definitional expansion of `canonV`. -/
lemma canonV_def : canonV = mkNonLocalVec ![![1, 1, 0], ![1, -1, 0], ![0, 0, 1]] := by rfl

/-- Canonical $\bar T_2$ neighbor $v'$ of $v$ (`XX = 1, YY = -1, YZ = -1, ZY = -1, ZZ = 1`). -/
noncomputable def canonVPrime : NonLocalVec :=
  mkNonLocalVec ![![1, 0, 0], ![0, -1, -1], ![0, -1, 1]]

/-- Definitional expansion of `canonVPrime`. -/
lemma canonVPrime_def :
    canonVPrime = mkNonLocalVec ![![1, 0, 0], ![0, -1, -1], ![0, -1, 1]] := by rfl

/-- The four representative Mermin vertices $w_0, w_1, w_2, w_3 \in \mathbb{R}^9$ that are
neighbors of $v'$ and non-neighbors of $v$ (with $w_1$ repaired to match its diagram and tight
inequalities). -/
noncomputable def wVec : Fin 4 → NonLocalVec
  | 0 => mkNonLocalVec ![![1, -1, 0], ![0, 0, -1], ![-1, -1, 0]]
  | 1 => mkNonLocalVec ![![1, -1, 0], ![-1, -1, 0], ![0, 0, 1]]
  | 2 => mkNonLocalVec ![![0, -1, 0], ![0, -1, 0], ![0, -1, 0]]
  | 3 => mkNonLocalVec ![![0, -1, 0], ![-1, 0, -1], ![-1, 0, 1]]

/-- Definitional expansion of `wVec 0`. -/
@[simp] lemma wVec_zero :
    wVec 0 = mkNonLocalVec ![![1, -1, 0], ![0, 0, -1], ![-1, -1, 0]] := by rfl

/-- Definitional expansion of `wVec 1`. -/
@[simp] lemma wVec_one :
    wVec 1 = mkNonLocalVec ![![1, -1, 0], ![-1, -1, 0], ![0, 0, 1]] := by rfl

/-- Definitional expansion of `wVec 2`. -/
@[simp] lemma wVec_two :
    wVec 2 = mkNonLocalVec ![![0, -1, 0], ![0, -1, 0], ![0, -1, 0]] := by rfl

/-- Definitional expansion of `wVec 3`. -/
@[simp] lemma wVec_three :
    wVec 3 = mkNonLocalVec ![![0, -1, 0], ![-1, 0, -1], ![-1, 0, 1]] := by rfl

/-- The printed tableau for $w_1$ in the source text, which duplicates $w_0$. -/
noncomputable def w1Printed : NonLocalVec :=
  wVec 0

/-- Definitional expansion of `w1Printed`. -/
lemma w1Printed_def : w1Printed = wVec 0 := by rfl

/-- Convex combination weights $p_i$ ($1/2$ for $i = 0, 1, 2$ and $2/3$ for $i = 3$). -/
noncomputable def uWeight : Fin 4 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 2
  | 2 => 1 / 2
  | 3 => 2 / 3

/-- Evaluation of `uWeight 0`. -/
@[simp] lemma uWeight_zero : uWeight 0 = 1 / 2 := by rfl
/-- Evaluation of `uWeight 1`. -/
@[simp] lemma uWeight_one : uWeight 1 = 1 / 2 := by rfl
/-- Evaluation of `uWeight 2`. -/
@[simp] lemma uWeight_two : uWeight 2 = 1 / 2 := by rfl
/-- Evaluation of `uWeight 3`. -/
@[simp] lemma uWeight_three : uWeight 3 = 2 / 3 := by rfl

/-- The four displayed tableaux $u_0, u_1, u_2, u_3 \in \mathbb{R}^9$ of vertices of
$\overline{\mathrm{MP}}$. -/
noncomputable def uVec : Fin 4 → NonLocalVec
  | 0 => mkNonLocalVec ![![1, 0, 0], ![1 / 2, -1 / 2, -1 / 2], ![-1 / 2, -1 / 2, 1 / 2]]
  | 1 => mkNonLocalVec ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]]
  | 2 => mkNonLocalVec ![![1 / 2, 0, 0], ![1 / 2, -1, 0], ![0, -1 / 2, 1 / 2]]
  | 3 => mkNonLocalVec ![![2 / 3, 1 / 3, 0], ![1 / 3, -2 / 3, -1 / 3], ![-1 / 3, 0, 1]]

/-- Definitional expansion of `uVec 0`. -/
@[simp] lemma uVec_zero :
    uVec 0 = mkNonLocalVec ![![1, 0, 0], ![1 / 2, -1 / 2, -1 / 2], ![-1 / 2, -1 / 2, 1 / 2]] := by
  rfl

/-- Definitional expansion of `uVec 1`. -/
@[simp] lemma uVec_one :
    uVec 1 = mkNonLocalVec ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]] := by rfl

/-- Definitional expansion of `uVec 2`. -/
@[simp] lemma uVec_two :
    uVec 2 = mkNonLocalVec ![![1 / 2, 0, 0], ![1 / 2, -1, 0], ![0, -1 / 2, 1 / 2]] := by rfl

/-- Definitional expansion of `uVec 3`. -/
@[simp] lemma uVec_three :
    uVec 3 = mkNonLocalVec ![![2 / 3, 1 / 3, 0], ![1 / 3, -2 / 3, -1 / 3], ![-1 / 3, 0, 1]] := by
  rfl

/-- The literal expression $p_i v + (p_i - 1) w_i$ printed in the source display for $u_i$. -/
noncomputable def uVecPrinted (i : Fin 4) : NonLocalVec :=
  uWeight i • canonV + (uWeight i - 1) • wVec i

/-- Definitional expansion of `uVecPrinted`. -/
lemma uVecPrinted_def (i : Fin 4) :
    uVecPrinted i = uWeight i • canonV + (uWeight i - 1) • wVec i := by rfl

/-- Build an `ExpectationVec` in $\mathbb{R}^{15}$ from Alice's $3$ local expectations, Bob's $3$
local expectations, and the $3 \times 3$ non-local expectation matrix. -/
noncomputable def mkExpectationVec (locA locB : Fin 3 → ℝ) (nl : Fin 3 → Fin 3 → ℝ) :
    ExpectationVec :=
  fun a =>
    if h1 : a.1.1 = 0 then
      locB (singleNonZeroEquiv ⟨a.1.2, fun h2 => a.2 (Prod.ext h1 h2)⟩)
    else if h2 : a.1.2 = 0 then
      locA (singleNonZeroEquiv ⟨a.1.1, h1⟩)
    else
      nl (singleNonZeroEquiv ⟨a.1.1, h1⟩) (singleNonZeroEquiv ⟨a.1.2, h2⟩)

/-- Evaluation of `mkExpectationVec` on Alice's $i$-th local Pauli. -/
@[simp]
lemma mkExpectationVec_alice (locA locB : Fin 3 → ℝ) (nl : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    mkExpectationVec locA locB nl (aliceLocalPauli i) = locA i := by
  have h0 : aliceIdx 0 = ((0, 1), 0) := rfl
  have h1 : aliceIdx 1 = ((1, 1), 0) := rfl
  have h2 : aliceIdx 2 = ((1, 0), 0) := rfl
  fin_cases i <;> simp [mkExpectationVec, h0, h1, h2]

/-- Evaluation of `mkExpectationVec` on Bob's $j$-th local Pauli. -/
@[simp]
lemma mkExpectationVec_bob (locA locB : Fin 3 → ℝ) (nl : Fin 3 → Fin 3 → ℝ) (j : Fin 3) :
    mkExpectationVec locA locB nl (bobLocalPauli j) = locB j := by
  have k0 : bobIdx 0 = (0, (0, 1)) := rfl
  have k1 : bobIdx 1 = (0, (1, 1)) := rfl
  have k2 : bobIdx 2 = (0, (1, 0)) := rfl
  fin_cases j <;> simp [mkExpectationVec, k0, k1, k2]

/-- Evaluation of `mkExpectationVec` on $A_i \otimes B_j$. -/
@[simp]
lemma mkExpectationVec_joint (locA locB : Fin 3 → ℝ) (nl : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    mkExpectationVec locA locB nl (jointNonLocalPauli i j) = nl i j := by
  have h0 : aliceIdx 0 = ((0, 1), 0) := rfl
  have h1 : aliceIdx 1 = ((1, 1), 0) := rfl
  have h2 : aliceIdx 2 = ((1, 0), 0) := rfl
  have k0 : bobIdx 0 = (0, (0, 1)) := rfl
  have k1 : bobIdx 1 = (0, (1, 1)) := rfl
  have k2 : bobIdx 2 = (0, (1, 0)) := rfl
  fin_cases i <;> fin_cases j <;> simp [mkExpectationVec, h0, h1, h2, k0, k1, k2]

/-- Non-local projection of `mkExpectationVec locA locB nl` equals `mkNonLocalVec nl`. -/
@[simp]
lemma piProj_mkExpectationVec (locA locB : Fin 3 → ℝ) (nl : Fin 3 → Fin 3 → ℝ) :
    piProj (mkExpectationVec locA locB nl) = mkNonLocalVec nl := by
  ext a
  obtain ⟨⟨i, j⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
  change mkExpectationVec locA locB nl (jointNonLocalPauli i j) =
    mkNonLocalVec nl (jointNonLocal i j)
  rw [mkExpectationVec_joint, mkNonLocalVec_jointNonLocal]

/-- Representatives $T_1, \dots, T_8 \in \mathbb{R}^{15}$ (indexed by `Fin 8` as `0..7`) of the
eight $\mathrm{Cl}_2$-orbit vertex types of $\Lambda_2$. -/
noncomputable def lambda2RepT : Fin 8 → ExpectationVec
  | 0 => mkExpectationVec ![0, 1, 1] ![0, 0, 0] ![![1, 1, 1], ![0, 0, 0], ![0, 0, 0]]
  | 1 => mkExpectationVec ![0, 0, 1] ![0, 0, 1] ![![1, 1, 0], ![1, -1, 0], ![0, 0, 1]]
  | 2 => mkExpectationVec ![-1 / 2, 0, 1] ![-1 / 2, -1 / 2, 1 / 2]
      ![![1, 0, 0], ![1 / 2, -1 / 2, -1 / 2], ![-1 / 2, -1 / 2, 1 / 2]]
  | 3 => mkExpectationVec ![0, -1 / 2, 0] ![1 / 2, -1 / 2, 1 / 2]
      ![![1 / 2, 1 / 2, 1 / 2], ![0, 0, 0], ![1 / 2, 1 / 2, 1 / 2]]
  | 4 => mkExpectationVec ![-1 / 2, 1 / 2, -1 / 2] ![-1 / 2, -1 / 2, -1 / 2]
      ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]]
  | 5 => mkExpectationVec ![-1 / 2, -1 / 2, 0] ![-1, 1 / 2, 1 / 2]
      ![![1 / 2, 0, 0], ![1 / 2, -1, 0], ![0, -1 / 2, 1 / 2]]
  | 6 => mkExpectationVec ![-1 / 3, -2 / 3, 2 / 3] ![-2 / 3, 1 / 3, 2 / 3]
      ![![2 / 3, 1 / 3, 0], ![1 / 3, -2 / 3, -1 / 3], ![-1 / 3, 0, 1]]
  | 7 => mkExpectationVec ![3 / 4, 1 / 4, 3 / 4] ![3 / 4, 1 / 2, 1 / 2]
      ![![1 / 2, 3 / 4, 1 / 4], ![1 / 2, -1 / 4, -1 / 4], ![1 / 2, 1 / 4, 3 / 4]]

/-- Definitional expansion of `lambda2RepT` on each index `0..7`. -/
@[simp] lemma lambda2RepT_zero :
    lambda2RepT 0 = mkExpectationVec ![0, 1, 1] ![0, 0, 0]
      ![![1, 1, 1], ![0, 0, 0], ![0, 0, 0]] := by rfl
/-- Definitional expansion of `lambda2RepT 1` ($T_2$). -/
@[simp] lemma lambda2RepT_one :
    lambda2RepT 1 = mkExpectationVec ![0, 0, 1] ![0, 0, 1]
      ![![1, 1, 0], ![1, -1, 0], ![0, 0, 1]] := by rfl
/-- Definitional expansion of `lambda2RepT 2` ($T_3$). -/
@[simp] lemma lambda2RepT_two :
    lambda2RepT 2 = mkExpectationVec ![-1 / 2, 0, 1] ![-1 / 2, -1 / 2, 1 / 2]
      ![![1, 0, 0], ![1 / 2, -1 / 2, -1 / 2], ![-1 / 2, -1 / 2, 1 / 2]] := by rfl
/-- Definitional expansion of `lambda2RepT 3` ($T_4$). -/
@[simp] lemma lambda2RepT_three :
    lambda2RepT 3 = mkExpectationVec ![0, -1 / 2, 0] ![1 / 2, -1 / 2, 1 / 2]
      ![![1 / 2, 1 / 2, 1 / 2], ![0, 0, 0], ![1 / 2, 1 / 2, 1 / 2]] := by rfl
/-- Definitional expansion of `lambda2RepT 4` ($T_5$). -/
@[simp] lemma lambda2RepT_four :
    lambda2RepT 4 = mkExpectationVec ![-1 / 2, 1 / 2, -1 / 2] ![-1 / 2, -1 / 2, -1 / 2]
      ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]] := by rfl
/-- Definitional expansion of `lambda2RepT 5` ($T_6$). -/
@[simp] lemma lambda2RepT_five :
    lambda2RepT 5 = mkExpectationVec ![-1 / 2, -1 / 2, 0] ![-1, 1 / 2, 1 / 2]
      ![![1 / 2, 0, 0], ![1 / 2, -1, 0], ![0, -1 / 2, 1 / 2]] := by rfl
/-- Definitional expansion of `lambda2RepT 6` ($T_7$). -/
@[simp] lemma lambda2RepT_six :
    lambda2RepT 6 = mkExpectationVec ![-1 / 3, -2 / 3, 2 / 3] ![-2 / 3, 1 / 3, 2 / 3]
      ![![2 / 3, 1 / 3, 0], ![1 / 3, -2 / 3, -1 / 3], ![-1 / 3, 0, 1]] := by rfl
/-- Definitional expansion of `lambda2RepT 7` ($T_8$). -/
@[simp] lemma lambda2RepT_seven :
    lambda2RepT 7 = mkExpectationVec ![3 / 4, 1 / 4, 3 / 4] ![3 / 4, 1 / 2, 1 / 2]
      ![![1 / 2, 3 / 4, 1 / 4], ![1 / 2, -1 / 4, -1 / 4], ![1 / 2, 1 / 4, 3 / 4]] := by rfl

end Papers.arxiv_2312_10734
