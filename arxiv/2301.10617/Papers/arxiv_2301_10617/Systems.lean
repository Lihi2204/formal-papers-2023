module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajíček, "Extended Nullstellensatz
   proof systems", arXiv:2301.10617v3, https://arxiv.org/abs/2301.10617, DOI:
   https://doi.org/10.1090/proc/16709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10617.Prerequisites.Logic.ProofComplexity.ExtendedNullstellensatz
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sections 1–2: Nullstellensatz, ENS, UENS, and Simulation

This module formalizes Sections 1 and 2 of Jan Krajíček, *"Extended Nullstellensatz proof
systems"* (`arXiv:2301.10617v3`).

## Main declarations

- `Papers.arxiv_2301_10617.PolyFamilyBounds`, `Papers.arxiv_2301_10617.ns_soundness`,
  `Papers.arxiv_2301_10617.ns_degree_mono`: polynomial growth bounds and Nullstellensatz
  soundness/monotonicity.
- `Papers.arxiv_2301_10617.ens_soundness`, `Papers.arxiv_2301_10617.disj_eval_all_zero`,
  `Papers.arxiv_2301_10617.disj_eval_some_nonzero`,
  `Papers.arxiv_2301_10617.disj_totalDegree_le`, `Papers.arxiv_2301_10617.uens_soundness`:
  soundness of `ENS` and `UENS` and companion disjunction evaluation/degree lemmas.
- `Papers.arxiv_2301_10617.companionToUnstructured`,
  `Papers.arxiv_2301_10617.companion_to_unstructured_simulation`,
  `Papers.arxiv_2301_10617.ens_to_uens_simulation`: simulation of companion extension
  polynomials and `ENS` refutations by `UENS` refutations of the same accuracy.
- `Papers.arxiv_2301_10617.errata_1_unstructured_generator_typo`,
  `Papers.arxiv_2301_10617.errata_ens_to_uens_hcard_obstruction`: compiling counterexamples
  for the earlier-draft generator typo in Lemma 2.5 and the $|\mathcal{E}| < e^{h/p}$ size
  requirement in Corollary 2.6.

## Source correspondence

- `main.tex` (Section 1, Eq. (2)):
  `PolyFamilyBounds`, `ns_soundness`, `ns_degree_mono`.
- `main.tex` (Section 2, Lemma 2.2, `disj`, Lemma 2.4):
  `ens_soundness`, `disj_eval_all_zero`, `disj_eval_some_nonzero`, `disj_totalDegree_le`,
  `uens_soundness`.
- `main.tex` (Lemma 2.5, Corollary 2.6):
  `companionToUnstructured`, `companion_to_unstructured_simulation`, `ens_to_uens_simulation`.

## Formalization Notes

- **Lemma 2.5 generator substitution** (`main.tex:345–353`, earlier draft): an earlier draft
  printed $E_{i, \overline{g}}$ instead of $E'_{i, \overline{g}}$ in the generating set
  (`errata_1_unstructured_generator_typo`; corrected to $E'_{i, \overline{g}}$ at
  `main.tex:350` in `v3`).
- **Corollary 2.6** (`main.tex:358–362`): fixed-accuracy simulation into
  `UENS` requires $|\mathcal{E}| < e^{h/p}$ (`errata_ens_to_uens_hcard_obstruction`).
-/

public section

namespace Papers.arxiv_2301_10617

open ProofComplexity

section PolynomialGrowthAndNS

/-- Polynomial size, variable-count, and degree growth bounds (Eq. (2)):
$|\mathcal{F}_n| \le n^c$, $|Var(\mathcal{F}_n)| \le n^c$, and $\max_{f \in \mathcal{F}_n} \deg(f)
\le c$. -/
@[expose, nolint defsWithUnderscore]
def PolyFamilyBounds (c n N : ℕ) {p : ℕ} {σ : Type*} [Fintype σ]
    (F : Finset (MvPolynomial σ (ZMod p))) : Prop :=
  F.card ≤ n ^ c ∧ Fintype.card σ ≤ N ∧ N ≤ n ^ c ∧ ∀ f ∈ F, f.totalDegree ≤ c

/-- Unfolding characterization of `PolyFamilyBounds`. -/
@[simp]
theorem polyFamilyBounds_iff (c n N : ℕ) {p : ℕ} {σ : Type*} [Fintype σ]
    (F : Finset (MvPolynomial σ (ZMod p))) :
    PolyFamilyBounds c n N F ↔
      F.card ≤ n ^ c ∧ Fintype.card σ ≤ N ∧ N ≤ n ^ c ∧ ∀ f ∈ F, f.totalDegree ≤ c :=
  Iff.rfl

/-- Nullstellensatz soundness (Section 1): if `F` admits an `NSRefutation` over $\mathbb{F}_p$,
then `F` has no solution in $\mathbb{F}_p$. -/
theorem ns_soundness {p : ℕ} [Fact p.Prime] {σ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : NSRefutation F) : IsUnsolvable F :=
  pf.isUnsolvable

/-- Degree monotonicity of Nullstellensatz refutations (`NSRefutation.mono`). -/
theorem ns_degree_mono {R : Type*} [CommRing R] {σ : Type*}
    {F₁ F₂ : Finset (MvPolynomial σ R)} (hsub : F₁ ⊆ F₂) (pf : NSRefutation F₁) :
    ∃ pf' : NSRefutation F₂, pf'.degree ≤ pf.degree :=
  ⟨pf.mono hsub, pf.degree_mono_le hsub⟩

end PolynomialGrowthAndNS

section ENSandUENS

/-- Lemma 2.2: if `F` admits a stratified `ENSRefutation` of any level $\ell \ge 1$
and accuracy $h \ge 1$ over $\mathbb{F}_p$, then `F` is unsolvable. -/
theorem ens_soundness {p : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : ENSRefutation p τ F) : IsUnsolvable F :=
  pf.isUnsolvable

/-- Disjunction simulation (Section 2, Eq. for $\mathsf{disj}_{\overline{g}}$): when all $g_j$
evaluate to `0`, $\mathsf{disj}_{\overline{g}}$ evaluates to `0`. -/
theorem disj_eval_all_zero {p m h : ℕ} {σ τ : Type*}
    {g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)} {r : Fin h → Fin m → τ}
    {v : σ ⊕ τ → ZMod p} (hz : ∀ j : Fin m, MvPolynomial.eval v (g j) = 0) :
    MvPolynomial.eval v (disjPoly g r) = 0 :=
  eval_disjPoly_of_forall_eq_zero hz

/-- Disjunction simulation: when some $g_i$ evaluates to a nonzero value in $\mathbb{F}_p$ and
the companion polynomial $E_{i, \overline{g}}$ vanishes, $\mathsf{disj}_{\overline{g}}$ evaluates
to `1`. -/
theorem disj_eval_some_nonzero {p m h : ℕ} [Fact p.Prime] {σ τ : Type*}
    {g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)} {r : Fin h → Fin m → τ} {i : Fin m}
    {v : σ ⊕ τ → ZMod p} (hgi : MvPolynomial.eval v (g i) ≠ 0)
    (hE : MvPolynomial.eval v (companionExtPoly g r i) = 0) :
    MvPolynomial.eval v (disjPoly g r) = 1 :=
  eval_disjPoly_of_ne_zero hgi hE

/-- Degree upper bound $\deg(\mathsf{disj}_{\overline{g}}) \le h (1 + \max_j \deg(g_j))$. -/
theorem disj_totalDegree_le {p m h : ℕ} {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ) :
    (disjPoly g r).totalDegree ≤ h * (1 + Finset.univ.sup fun j ↦ (g j).totalDegree) :=
  totalDegree_disjPoly_le g r

/-- Lemma 2.4: if $h \ge 1$ and $\mathcal{E}$ is a set of unstructured extension
polynomials of accuracy $h$ with $|\mathcal{E}| < e^{h/p}$ such that $\mathcal{F} \cup
\mathcal{E} \cup \mathcal{R}(\mathcal{E})$ has an NS-refutation, then $\mathcal{F}$ is
unsolvable. -/
theorem uens_soundness {p : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : UENSRefutation p τ F) : IsUnsolvable F :=
  pf.isUnsolvable

end ENSandUENS

section SimulationHelpers

private lemma totalDegree_X_le_one_local {R : Type*} [CommRing R] {α : Type*} (x : α) :
    (MvPolynomial.X x : MvPolynomial α R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]; simpa using MvPolynomial.totalDegree_monomial_le (Finsupp.single x 1) (1 : R)

private lemma totalDegree_pow_le {R : Type*} [CommRing R] {α : Type*}
    (f : MvPolynomial α R) (k : ℕ) : (f ^ k).totalDegree ≤ k * f.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have : k * f.totalDegree + f.totalDegree = (k + 1) * f.totalDegree := by ring
    omega

private lemma totalDegree_finset_sum_le {R : Type*} [CommRing R] {α ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial α R) (B : ℕ)
    (hB : ∀ i ∈ s, (f i).totalDegree ≤ B) :
    (∑ i ∈ s, f i).totalDegree ≤ B :=
  MvPolynomial.totalDegree_finsetSum_le fun i hi ↦ hB i hi

private lemma geom_sub_id {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    (a - 1) * ∑ t ∈ Finset.range k, a ^ t = a ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma frobenius_var_poly {p : ℕ} [Fact p.Prime] {σ τ : Type*} (z : σ ⊕ τ) :
    ∃ (q : MvPolynomial (σ ⊕ τ) (ZMod p)) (ax : MvPolynomial (σ ⊕ τ) (ZMod p)),
      (ax = (match z with | Sum.inl x => booleanAxiom (Sum.inl x)
                          | Sum.inr r => fieldAxiom p (Sum.inr r))) ∧
      (MvPolynomial.X z) ^ p - MvPolynomial.X z = q * ax ∧
      (q * ax).totalDegree ≤ p := by
  have hp2 : 2 ≤ p := (Fact.out (p := p.Prime)).two_le
  cases z with
  | inl x =>
    refine ⟨∑ s ∈ Finset.range (p - 1), (MvPolynomial.X (Sum.inl x)) ^ s,
      booleanAxiom (Sum.inl x), rfl, ?_, ?_⟩
    · rw [booleanAxiom_def]
      have hfac : (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ 2 -
          MvPolynomial.X (Sum.inl x) =
          MvPolynomial.X (Sum.inl x) * (MvPolynomial.X (Sum.inl x) - 1) := by ring
      have hrearr : (∑ s ∈ Finset.range (p - 1),
            (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ s) *
          (MvPolynomial.X (Sum.inl x) ^ 2 - MvPolynomial.X (Sum.inl x)) =
          MvPolynomial.X (Sum.inl x) * ((MvPolynomial.X (Sum.inl x) - 1) *
            ∑ s ∈ Finset.range (p - 1), MvPolynomial.X (Sum.inl x) ^ s) := by
        rw [hfac]; ring
      rw [hrearr, geom_sub_id, mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hq : (∑ s ∈ Finset.range (p - 1),
          (MvPolynomial.X (Sum.inl x) :
            MvPolynomial (σ ⊕ τ) (ZMod p)) ^ s).totalDegree ≤ p - 2 := by
        refine totalDegree_finset_sum_le _ _ (p - 2) fun s hs ↦ ?_
        rw [Finset.mem_range] at hs
        calc ((MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ s).totalDegree
            ≤ s * (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)).totalDegree :=
              totalDegree_pow_le _ s
          _ ≤ s * 1 := Nat.mul_le_mul_left s (totalDegree_X_le_one_local _)
          _ ≤ p - 2 := by omega
      have hax : (booleanAxiom (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)).totalDegree ≤ 2 := by
        rw [booleanAxiom_def]
        have hx1 := totalDegree_X_le_one_local (R := ZMod p) (Sum.inl x : σ ⊕ τ)
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (hx1.trans (by omega)))
        exact (totalDegree_pow_le _ 2).trans (by omega)
      omega
  | inr r =>
    refine ⟨1, fieldAxiom p (Sum.inr r), rfl, ?_, ?_⟩
    · rw [fieldAxiom_def, one_mul]
    · rw [one_mul, fieldAxiom_def]
      have hx1 := totalDegree_X_le_one_local (R := ZMod p) (Sum.inr r : σ ⊕ τ)
      have hxp := totalDegree_pow_le (MvPolynomial.X (Sum.inr r) : MvPolynomial (σ ⊕ τ) (ZMod p)) p
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · nlinarith
      · omega

private lemma frobenius_monomial_one {p : ℕ} [Fact p.Prime] {σ τ : Type*}
    (m : (σ ⊕ τ) →₀ ℕ) :
    ∃ (S_x : Finset σ) (S_r : Finset τ)
      (cx : σ → MvPolynomial (σ ⊕ τ) (ZMod p)) (cr : τ → MvPolynomial (σ ⊕ τ) (ZMod p)),
      (MvPolynomial.monomial m (1 : ZMod p)) ^ p - MvPolynomial.monomial m (1 : ZMod p) =
        (∑ x ∈ S_x, cx x * booleanAxiom (Sum.inl x)) +
        (∑ r ∈ S_r, cr r * fieldAxiom p (Sum.inr r)) ∧
      (∀ x ∈ S_x, (cx x * booleanAxiom (Sum.inl x)).totalDegree ≤ p * (m.sum fun _ e ↦ e)) ∧
      (∀ r ∈ S_r, (cr r * fieldAxiom p (Sum.inr r)).totalDegree ≤ p * (m.sum fun _ e ↦ e)) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out (p := p.Prime)).two_le
  induction m using Finsupp.induction with
  | zero =>
    refine ⟨∅, ∅, fun _ ↦ 0, fun _ ↦ 0, by simp, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | single_add z k m' hz hk ih =>
    obtain ⟨S_x', S_r', cx', cr', heq', hdegx', hdegr'⟩ := ih
    obtain ⟨qz, axz, haxz_eq, hvar_eq, hvar_deg⟩ := frobenius_var_poly (p := p) z
    have hm_poly : MvPolynomial.monomial (Finsupp.single z k + m') (1 : ZMod p) =
        (MvPolynomial.X z) ^ k * MvPolynomial.monomial m' 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
    have hsum_m : ((Finsupp.single z k + m').sum fun _ e ↦ e) =
        k + (m'.sum fun _ e ↦ e) := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    let A : MvPolynomial (σ ⊕ τ) (ZMod p) := (MvPolynomial.X z) ^ k
    let B : MvPolynomial (σ ⊕ τ) (ZMod p) := MvPolynomial.monomial m' 1
    let polyK : MvPolynomial (σ ⊕ τ) (ZMod p) :=
      ∑ t ∈ Finset.range k, ((MvPolynomial.X z) ^ p) ^ t * (MvPolynomial.X z) ^ (k - 1 - t)
    have hA_sub : A ^ p - A = (qz * polyK) * axz := by
      dsimp only [A, polyK]
      rw [← pow_mul, mul_comm k p, pow_mul]
      let f_t : ℕ → MvPolynomial (σ ⊕ τ) (ZMod p) :=
        fun t ↦ ((MvPolynomial.X z) ^ p) ^ t * (MvPolynomial.X z) ^ (k - t)
      have htele_sum : (∑ t ∈ Finset.range k,
          ((MvPolynomial.X z : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ p) ^ t *
            (MvPolynomial.X z) ^ (k - 1 - t)) *
          ((MvPolynomial.X z) ^ p - MvPolynomial.X z) =
          ((MvPolynomial.X z) ^ p) ^ k - (MvPolynomial.X z) ^ k := by
        rw [Finset.sum_mul]
        have hterm : ∀ t ∈ Finset.range k,
            (((MvPolynomial.X z : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ p) ^ t *
              (MvPolynomial.X z) ^ (k - 1 - t)) *
              ((MvPolynomial.X z) ^ p - MvPolynomial.X z) =
            f_t (t + 1) - f_t t := by
          intro t ht
          rw [Finset.mem_range] at ht
          dsimp only [f_t]
          have hpow1 : ((MvPolynomial.X z : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ p) ^ (t + 1) =
              ((MvPolynomial.X z) ^ p) ^ t * (MvPolynomial.X z) ^ p := pow_succ _ t
          have hpow2 : (MvPolynomial.X z : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ (k - t) =
              (MvPolynomial.X z) ^ (k - 1 - t) * MvPolynomial.X z := by
            rw [← pow_succ]; congr 1; omega
          rw [hpow1, hpow2]
          simp only [Nat.sub_add_eq, Nat.sub_right_comm]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub f_t k]
        simp [f_t]
      rw [← htele_sum, hvar_eq]
      ring
    have hx1 : (MvPolynomial.X z : MvPolynomial (σ ⊕ τ) (ZMod p)).totalDegree ≤ 1 :=
      totalDegree_X_le_one_local z
    have hpolyK_deg : polyK.totalDegree ≤ p * (k - 1) := by
      refine totalDegree_finset_sum_le _ _ (p * (k - 1)) fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (((MvPolynomial.X z : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ p) ^ t).totalDegree ≤
          p * t := by
        rw [← pow_mul]
        exact (totalDegree_pow_le _ _).trans
          ((Nat.mul_le_mul_left (p * t) hx1).trans_eq (Nat.mul_one _))
      have h2 : ((MvPolynomial.X z : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ (k - 1 - t)).totalDegree ≤
          k - 1 - t :=
        (totalDegree_pow_le _ _).trans
          ((Nat.mul_le_mul_left (k - 1 - t) hx1).trans_eq (Nat.mul_one _))
      have htk : t ≤ k - 1 := by omega
      refine (Nat.add_le_add h1 h2).trans ?_
      calc p * t + (k - 1 - t)
          ≤ p * t + p * (k - 1 - t) :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _
        _ = p * (t + (k - 1 - t)) := by ring
        _ = p * (k - 1) := by congr 1; omega
    have hB_deg : B.totalDegree ≤ m'.sum fun _ e ↦ e :=
      MvPolynomial.totalDegree_monomial_le m' 1
    have hA_deg : A.totalDegree ≤ k :=
      (totalDegree_pow_le _ k).trans ((Nat.mul_le_mul_left k hx1).trans_eq (Nat.mul_one _))
    have hhead_deg : ((qz * polyK * B ^ p) * axz).totalDegree ≤
        p * ((Finsupp.single z k + m').sum fun _ e ↦ e) := by
      rw [show (qz * polyK * B ^ p) * axz = (qz * axz) * (polyK * B ^ p) by ring]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hpb : (polyK * B ^ p).totalDegree ≤ p * (k - 1) + p * (m'.sum fun _ e ↦ e) :=
        (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hpolyK_deg
          ((totalDegree_pow_le _ p).trans (Nat.mul_le_mul_left p hB_deg)))
      rw [hsum_m]
      have hk_eq : p + (p * (k - 1) + p * (m'.sum fun _ e ↦ e)) =
          p * (k + (m'.sum fun _ e ↦ e)) := by
        cases k with
        | zero => contradiction
        | succ k' => simp; ring
      omega
    have hsplit : (A * B) ^ p - A * B = ((qz * polyK * B ^ p) * axz) +
        ((∑ x ∈ S_x', (A * cx' x) * booleanAxiom (Sum.inl x)) +
         (∑ r ∈ S_r', (A * cr' r) * fieldAxiom p (Sum.inr r))) := by
      have hring : (A * B) ^ p - A * B = (A ^ p - A) * B ^ p + A * (B ^ p - B) := by ring
      rw [hring, hA_sub, heq', mul_add, Finset.mul_sum]
      congr 1
      · ring
      · congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
    cases z with
    | inl x₀ =>
      refine ⟨insert x₀ S_x', S_r',
        fun x ↦ (if x = x₀ then qz * polyK * B ^ p else 0) + (if x ∈ S_x' then A * cx' x else 0),
        fun r ↦ A * cr' r, ?_, ?_, ?_⟩
      · rw [hm_poly]; change (A * B) ^ p - A * B = _; rw [hsplit]
        have hx₀_sum : ∑ x ∈ insert x₀ S_x',
            ((if x = x₀ then qz * polyK * B ^ p else 0) + (if x ∈ S_x' then A * cx' x else 0)) *
              booleanAxiom (Sum.inl x) =
            (qz * polyK * B ^ p) * booleanAxiom (Sum.inl x₀) +
              ∑ x ∈ S_x', (A * cx' x) * booleanAxiom (Sum.inl x) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          · simp [Finset.sum_ite_eq']
          · by_cases hx₀ : x₀ ∈ S_x'
            · rw [Finset.insert_eq_of_mem hx₀]
              refine Finset.sum_congr rfl fun x hx ↦ by simp [hx]
            · rw [Finset.sum_insert hx₀, ite_eq_right hx₀, zero_mul, zero_add]
              refine Finset.sum_congr rfl fun x hx ↦ by simp [hx]
        rw [hx₀_sum, haxz_eq]; ring
      · intro x hx
        rw [add_mul]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · split_ifs with h1
          · subst h1; dsimp only at haxz_eq; rw [← haxz_eq]; exact hhead_deg
          · simp
        · split_ifs with h2
          · rw [mul_assoc, hsum_m]
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            have := hdegx' x h2; nlinarith
          · simp
      · intro r hr
        rw [mul_assoc, hsum_m]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have := hdegr' r hr; nlinarith
    | inr r₀ =>
      refine ⟨S_x', insert r₀ S_r',
        fun x ↦ A * cx' x,
        fun r ↦ (if r = r₀ then qz * polyK * B ^ p else 0) + (if r ∈ S_r' then A * cr' r else 0),
        ?_, ?_, ?_⟩
      · rw [hm_poly]; change (A * B) ^ p - A * B = _; rw [hsplit]
        have hr₀_sum : ∑ r ∈ insert r₀ S_r',
            ((if r = r₀ then qz * polyK * B ^ p else 0) + (if r ∈ S_r' then A * cr' r else 0)) *
              fieldAxiom p (Sum.inr r) =
            (qz * polyK * B ^ p) * fieldAxiom p (Sum.inr r₀) +
              ∑ r ∈ S_r', (A * cr' r) * fieldAxiom p (Sum.inr r) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          · simp [Finset.sum_ite_eq']
          · by_cases hr₀ : r₀ ∈ S_r'
            · rw [Finset.insert_eq_of_mem hr₀]
              refine Finset.sum_congr rfl fun r hr ↦ by simp [hr]
            · rw [Finset.sum_insert hr₀, ite_eq_right hr₀, zero_mul, zero_add]
              refine Finset.sum_congr rfl fun r hr ↦ by simp [hr]
        rw [hr₀_sum, haxz_eq]; ring
      · intro x hx
        rw [mul_assoc, hsum_m]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have := hdegx' x hx; nlinarith
      · intro r hr
        rw [add_mul]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · split_ifs with h1
          · subst h1; dsimp only at haxz_eq; rw [← haxz_eq]; exact hhead_deg
          · simp
        · split_ifs with h2
          · rw [mul_assoc, hsum_m]
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            have := hdegr' r h2; nlinarith
          · simp

private lemma frobenius_poly {p : ℕ} [Fact p.Prime] {σ τ : Type*}
    (f : MvPolynomial (σ ⊕ τ) (ZMod p)) :
    ∃ (S_x : Finset σ) (S_r : Finset τ)
      (cx : σ → MvPolynomial (σ ⊕ τ) (ZMod p)) (cr : τ → MvPolynomial (σ ⊕ τ) (ZMod p)),
      f ^ p - f =
        (∑ x ∈ S_x, cx x * booleanAxiom (Sum.inl x)) +
        (∑ r ∈ S_r, cr r * fieldAxiom p (Sum.inr r)) ∧
      (∀ x ∈ S_x, (cx x * booleanAxiom (Sum.inl x)).totalDegree ≤ p * f.totalDegree) ∧
      (∀ r ∈ S_r, (cr r * fieldAxiom p (Sum.inr r)).totalDegree ≤ p * f.totalDegree) := by
  classical
  have hp0 : p ≠ 0 := (Fact.out (p := p.Prime)).ne_zero
  have hsub : ∀ s : Finset ((σ ⊕ τ) →₀ ℕ), s ⊆ f.support →
      ∃ (S_x : Finset σ) (S_r : Finset τ)
        (cx : σ → MvPolynomial (σ ⊕ τ) (ZMod p)) (cr : τ → MvPolynomial (σ ⊕ τ) (ZMod p)),
        (∑ m ∈ s, MvPolynomial.monomial m (f.coeff m)) ^ p -
          (∑ m ∈ s, MvPolynomial.monomial m (f.coeff m)) =
          (∑ x ∈ S_x, cx x * booleanAxiom (Sum.inl x)) +
          (∑ r ∈ S_r, cr r * fieldAxiom p (Sum.inr r)) ∧
        (∀ x ∈ S_x, (cx x * booleanAxiom (Sum.inl x)).totalDegree ≤ p * f.totalDegree) ∧
        (∀ r ∈ S_r, (cr r * fieldAxiom p (Sum.inr r)).totalDegree ≤ p * f.totalDegree) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨∅, ∅, fun _ ↦ 0, fun _ ↦ 0, ?_, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
      simp [hp0]
    | insert m s hm ih =>
      have hm_supp : m ∈ f.support := hs (Finset.mem_insert_self m s)
      have hs_sub : s ⊆ f.support := fun m' hm' ↦ hs (Finset.mem_insert_of_mem hm')
      obtain ⟨S_x₁, S_r₁, cx₁, cr₁, heq₁, hdx₁, hdr₁⟩ :=
        frobenius_monomial_one (p := p) (σ := σ) (τ := τ) m
      obtain ⟨S_x₂, S_r₂, cx₂, cr₂, heq₂, hdx₂, hdr₂⟩ := ih hs_sub
      let c := f.coeff m
      have hmc : MvPolynomial.monomial m c = MvPolynomial.C c * MvPolynomial.monomial m 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      have hm_le : (m.sum fun _ e ↦ e) ≤ f.totalDegree := MvPolynomial.le_totalDegree hm_supp
      have hterm_eq : (MvPolynomial.monomial m c) ^ p - MvPolynomial.monomial m c =
          (∑ x ∈ S_x₁, (MvPolynomial.C c * cx₁ x) * booleanAxiom (Sum.inl x)) +
          (∑ r ∈ S_r₁, (MvPolynomial.C c * cr₁ r) * fieldAxiom p (Sum.inr r)) := by
        rw [hmc, mul_pow, ← map_pow, ZMod.pow_card, ← mul_sub, heq₁, mul_add,
          Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
      refine ⟨S_x₁ ∪ S_x₂, S_r₁ ∪ S_r₂,
        fun x ↦ (if x ∈ S_x₁ then MvPolynomial.C c * cx₁ x else 0) +
          (if x ∈ S_x₂ then cx₂ x else 0),
        fun r ↦ (if r ∈ S_r₁ then MvPolynomial.C c * cr₁ r else 0) +
          (if r ∈ S_r₂ then cr₂ r else 0),
        ?_, ?_, ?_⟩
      · rw [Finset.sum_insert hm, add_pow_char, add_sub_add_comm]
        dsimp only [c] at hterm_eq
        rw [hterm_eq, heq₂]
        have hx_sum : ∑ x ∈ S_x₁ ∪ S_x₂,
            ((if x ∈ S_x₁ then MvPolynomial.C (f.coeff m) * cx₁ x else 0) +
              (if x ∈ S_x₂ then cx₂ x else 0)) * booleanAxiom (Sum.inl x) =
            (∑ x ∈ S_x₁, (MvPolynomial.C (f.coeff m) * cx₁ x) * booleanAxiom (Sum.inl x)) +
              (∑ x ∈ S_x₂, cx₂ x * booleanAxiom (Sum.inl x)) := by
          simp_rw [add_mul, ite_zero_mul, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr Finset.subset_union_left]
          · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr Finset.subset_union_right]
        have hr_sum : ∑ r ∈ S_r₁ ∪ S_r₂,
            ((if r ∈ S_r₁ then MvPolynomial.C (f.coeff m) * cr₁ r else 0) +
              (if r ∈ S_r₂ then cr₂ r else 0)) * fieldAxiom p (Sum.inr r) =
            (∑ r ∈ S_r₁, (MvPolynomial.C (f.coeff m) * cr₁ r) * fieldAxiom p (Sum.inr r)) +
              (∑ r ∈ S_r₂, cr₂ r * fieldAxiom p (Sum.inr r)) := by
          simp_rw [add_mul, ite_zero_mul, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr Finset.subset_union_left]
          · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr Finset.subset_union_right]
        rw [hx_sum, hr_sum]; ring
      · intro x _
        rw [add_mul]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · split_ifs with h1
          · rw [mul_assoc]
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            have h1' := (hdx₁ x h1).trans (Nat.mul_le_mul_left p hm_le)
            simpa [MvPolynomial.totalDegree_C] using h1'
          · simp
        · split_ifs with h2
          · exact hdx₂ x h2
          · simp
      · intro r _
        rw [add_mul]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · split_ifs with h1
          · rw [mul_assoc]
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            have h1' := (hdr₁ r h1).trans (Nat.mul_le_mul_left p hm_le)
            simpa [MvPolynomial.totalDegree_C] using h1'
          · simp
        · split_ifs with h2
          · exact hdr₂ r h2
          · simp
  simpa [← f.as_sum] using hsub f.support Finset.Subset.rfl

end SimulationHelpers

section SimulationAndCorollary

/-- Unstructured extension polynomial $E'_{i, \overline{g}} := \prod_{u < h}
(g_i^{p-2}(1 - \sum_{j \ne i} r_{u, j} g_j) - r_{u, i})$ simulating the companion extension
polynomial $E_{i, \overline{g}}$ of accuracy `h` (Lemma 2.5). -/
@[expose, nolint defsWithUnderscore]
noncomputable def companionToUnstructured {p m h : ℕ} [Fact p.Prime] {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ)
    (hr_inj : Function.Injective2 r) (hr_fresh : ∀ u j k, Sum.inr (r u j) ∉ (g k).vars)
    (i : Fin m) : UnstructuredExtPoly p σ τ h where
  g u := (g i) ^ (p - 2) *
    (1 - ∑ j ∈ Finset.univ.erase i, MvPolynomial.X (Sum.inr (r u j)) * g j)
  extVar u := r u i
  extVar_injective _ _ heq := (hr_inj.eq_iff.mp heq).1
  not_mem_vars u v hmem := by
    classical
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hmem) with hgi | hrest
    · have hpow := MvPolynomial.vars_pow (g i) (p - 2) hgi
      exact hr_fresh u i i hpow
    · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := 1) hrest) with h1 | hsum
      · rw [MvPolynomial.vars_one] at h1; exact Finset.notMem_empty _ h1
      · obtain ⟨j, hj_mem, hj_v⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hsum)
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hj_v) with hX | hgj
        · rw [MvPolynomial.vars_X, Finset.mem_singleton, Sum.inr.injEq, hr_inj.eq_iff] at hX
          exact (Finset.ne_of_mem_erase hj_mem) hX.2.symm
        · exact hr_fresh u i j hgj

/-- Lemma 2.5 (`[BIKPRS, Thm. 6.14(1)]`): for every companion extension polynomial
$E_{i, \overline{g}}$ of accuracy $h \ge 1$, the unstructured extension polynomial
$E'_{i, \overline{g}} = \mathrm{companionToUnstructured}$ of the same accuracy expresses
$E_{i, \overline{g}}$ in $\mathbb{F}_p[\overline{x}, \overline{r}]$ as a polynomial linear
combination of $E'_{i, \overline{g}}$, $x^2 - x$ ($x \in \sigma$), and $r^p - r$ ($r \in \tau$)
of degree at most $(p h + 1) \max_j \deg(g_j) + h$. -/
theorem companion_to_unstructured_simulation {p m h : ℕ} [Fact p.Prime] (hh : 1 ≤ h) {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ)
    (hr_inj : Function.Injective2 r) (hr_fresh : ∀ u j k, Sum.inr (r u j) ∉ (g k).vars)
    (i : Fin m) :
    let E' := companionToUnstructured g r hr_inj hr_fresh i
    let D := Finset.univ.sup fun j ↦ (g j).totalDegree
    ∃ (cofE : MvPolynomial (σ ⊕ τ) (ZMod p))
      (S_x : Finset σ) (S_r : Finset τ)
      (cx : σ → MvPolynomial (σ ⊕ τ) (ZMod p)) (cr : τ → MvPolynomial (σ ⊕ τ) (ZMod p)),
      companionExtPoly g r i =
        cofE * E'.poly +
        (∑ x ∈ S_x, cx x * booleanAxiom (Sum.inl x)) +
        (∑ z ∈ S_r, cr z * fieldAxiom p (Sum.inr z)) ∧
      (cofE * E'.poly).totalDegree ≤ (p * h + 1) * D + h ∧
      (∀ x ∈ S_x, (cx x * booleanAxiom (Sum.inl x)).totalDegree ≤ (p * h + 1) * D + h) ∧
      (∀ z ∈ S_r, (cr z * fieldAxiom p (Sum.inr z)).totalDegree ≤ (p * h + 1) * D + h) := by
  classical
  intro E' D
  have hp2 : 2 ≤ p := (Fact.out (p := p.Prime)).two_le
  have hgi_le : (g i).totalDegree ≤ D :=
    Finset.le_sup (f := fun j ↦ (g j).totalDegree) (Finset.mem_univ i)
  let R_excl (u : Fin h) : MvPolynomial (σ ⊕ τ) (ZMod p) :=
    1 - ∑ j ∈ Finset.univ.erase i, MvPolynomial.X (Sum.inr (r u j)) * g j
  let A (u : Fin h) : MvPolynomial (σ ⊕ τ) (ZMod p) := companionFactor g r u
  let C (u : Fin h) : MvPolynomial (σ ⊕ τ) (ZMod p) :=
    (g i) ^ (p - 2) * R_excl u - MvPolynomial.X (Sum.inr (r u i))
  have hR_deg : ∀ u : Fin h, (R_excl u).totalDegree ≤ D + 1 := fun u ↦ by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine totalDegree_finset_sum_le _ _ (D + 1) fun j _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_X_le_one_local (R := ZMod p) (Sum.inr (r u j) : σ ⊕ τ)
    have h2 : (g j).totalDegree ≤ D :=
      Finset.le_sup (f := fun k ↦ (g k).totalDegree) (Finset.mem_univ j)
    omega
  have hA_deg : ∀ u : Fin h, (A u).totalDegree ≤ D + 1 := fun u ↦ by
    dsimp only [A]; rw [companionFactor_def]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine totalDegree_finset_sum_le _ _ (D + 1) fun j _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_X_le_one_local (R := ZMod p) (Sum.inr (r u j) : σ ⊕ τ)
    have h2 : (g j).totalDegree ≤ D :=
      Finset.le_sup (f := fun k ↦ (g k).totalDegree) (Finset.mem_univ j)
    omega
  have hC_deg : ∀ u : Fin h, (C u).totalDegree ≤ (p - 1) * D + 1 := fun u ↦ by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : ((g i) ^ (p - 2)).totalDegree ≤ (p - 2) * D :=
        (totalDegree_pow_le _ _).trans (Nat.mul_le_mul_left _ hgi_le)
      have h2 := hR_deg u
      have : (p - 2) * D + (D + 1) = (p - 1) * D + 1 := by
        calc (p - 2) * D + (D + 1) = ((p - 2) + 1) * D + 1 := by ring
          _ = (p - 1) * D + 1 := by congr 2; omega
      omega
    · exact (totalDegree_X_le_one_local _).trans (by omega)
  have hstep_id : ∀ u : Fin h,
      g i * A u - (g i * C u) * g i = -(R_excl u) * ((g i) ^ p - g i) := fun u ↦ by
    have hA_eq : A u = R_excl u - MvPolynomial.X (Sum.inr (r u i)) * g i := by
      dsimp only [A]; rw [companionFactor_def]
      dsimp only [R_excl]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    have hpowp : (g i) ^ p = (g i) ^ (p - 2) * g i * g i := by
      calc (g i) ^ p = (g i) ^ ((p - 2) + 2) := by congr 1; omega
        _ = (g i) ^ (p - 2) * (g i) ^ 2 := pow_add _ _ _
        _ = (g i) ^ (p - 2) * g i * g i := by ring
    dsimp only [C]
    rw [hA_eq, hpowp]
    ring
  have htele : ∀ n : ℕ, (hn : n ≤ h) →
      ∃ rem : MvPolynomial (σ ⊕ τ) (ZMod p),
        g i * (∏ u ∈ Finset.univ.filter (fun u : Fin h ↦ u.1 < n), A u) =
          (g i) ^ (n + 1) * (∏ u ∈ Finset.univ.filter (fun u : Fin h ↦ u.1 < n), C u) +
            rem * ((g i) ^ p - g i) ∧
        (n = 0 → rem = 0) ∧
        rem.totalDegree ≤ (n - 1) * (p * D + 1) + (D + 1) := by
    intro n hn; induction n with
    | zero =>
      refine ⟨0, ?_, fun _ ↦ rfl, by simp⟩
      have hemp : (Finset.univ.filter (fun u : Fin h ↦ u.1 < 0)) = ∅ := by ext u; simp
      rw [hemp]
      simp only [Finset.prod_empty, mul_one, zero_add, pow_one, zero_mul, add_zero]
    | succ n ih =>
      obtain ⟨rem₀, heq₀, hrem₀_zero, hdeg₀⟩ := ih (Nat.le_of_succ_le hn)
      let u₀ : Fin h := ⟨n, hn⟩
      have hfilt : (Finset.univ.filter (fun u : Fin h ↦ u.1 < n + 1)) =
          insert u₀ (Finset.univ.filter (fun u : Fin h ↦ u.1 < n)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, u₀]; omega
      have hnotmem : u₀ ∉ (Finset.univ.filter (fun u : Fin h ↦ u.1 < n)) := by
        simp [u₀]
      let PA := ∏ u ∈ Finset.univ.filter (fun u : Fin h ↦ u.1 < n), A u
      let PC := ∏ u ∈ Finset.univ.filter (fun u : Fin h ↦ u.1 < n), C u
      have hPA_deg : PA.totalDegree ≤ n * (D + 1) := by
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        calc ∑ u ∈ Finset.univ.filter (fun u : Fin h ↦ u.1 < n), (A u).totalDegree
            ≤ ∑ _u ∈ Finset.univ.filter (fun u : Fin h ↦ u.1 < n), (D + 1) :=
              Finset.sum_le_sum fun u _ ↦ hA_deg u
          _ = (Finset.univ.filter (fun u : Fin h ↦ u.1 < n)).card * (D + 1) := by simp
          _ ≤ n * (D + 1) := Nat.mul_le_mul_right _ (by
              have hsub : (Finset.univ.filter (fun u : Fin h ↦ u.1 < n)).image Fin.val ⊆
                  Finset.range n := fun x hx ↦ by
                obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
              calc (Finset.univ.filter (fun u : Fin h ↦ u.1 < n)).card
                  = ((Finset.univ.filter (fun u : Fin h ↦ u.1 < n)).image Fin.val).card :=
                    (Finset.card_image_of_injective _ Fin.val_injective).symm
                _ ≤ (Finset.range n).card := Finset.card_le_card hsub
                _ = n := Finset.card_range n)
      have hPC_deg : PC.totalDegree ≤ n * ((p - 1) * D + 1) := by
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        calc ∑ u ∈ Finset.univ.filter (fun u : Fin h ↦ u.1 < n), (C u).totalDegree
            ≤ ∑ _u ∈ Finset.univ.filter (fun u : Fin h ↦ u.1 < n), ((p - 1) * D + 1) :=
              Finset.sum_le_sum fun u _ ↦ hC_deg u
          _ = (Finset.univ.filter (fun u : Fin h ↦ u.1 < n)).card * ((p - 1) * D + 1) := by simp
          _ ≤ n * ((p - 1) * D + 1) := Nat.mul_le_mul_right _ (by
              have hsub : (Finset.univ.filter (fun u : Fin h ↦ u.1 < n)).image Fin.val ⊆
                  Finset.range n := fun x hx ↦ by
                obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
              calc (Finset.univ.filter (fun u : Fin h ↦ u.1 < n)).card
                  = ((Finset.univ.filter (fun u : Fin h ↦ u.1 < n)).image Fin.val).card :=
                    (Finset.card_image_of_injective _ Fin.val_injective).symm
                _ ≤ (Finset.range n).card := Finset.card_le_card hsub
                _ = n := Finset.card_range n)
      refine ⟨rem₀ * A u₀ + (g i) ^ n * PC * (-R_excl u₀), ?_, fun h0 ↦ by omega, ?_⟩
      · rw [hfilt, Finset.prod_insert hnotmem, Finset.prod_insert hnotmem, pow_succ]
        change g i * (A u₀ * PA) = (g i) ^ (n + 1) * g i * (C u₀ * PC) +
          (rem₀ * A u₀ + (g i) ^ n * PC * (-R_excl u₀)) * ((g i) ^ p - g i)
        have h1 : g i * (A u₀ * PA) = (g i * PA) * A u₀ := by ring
        rw [h1, heq₀]
        have hstep := sub_eq_iff_eq_add.mp (hstep_id u₀)
        calc ((g i) ^ (n + 1) * PC + rem₀ * ((g i) ^ p - g i)) * A u₀
            = (g i) ^ n * PC * (g i * A u₀) + rem₀ * A u₀ * ((g i) ^ p - g i) := by
                rw [pow_succ]; ring
          _ = (g i) ^ n * PC * (-R_excl u₀ * ((g i) ^ p - g i) + (g i * C u₀) * g i) +
              rem₀ * A u₀ * ((g i) ^ p - g i) := by rw [hstep]
          _ = (g i) ^ (n + 1) * g i * (C u₀ * PC) +
              (rem₀ * A u₀ + (g i) ^ n * PC * (-R_excl u₀)) * ((g i) ^ p - g i) := by
                simp only [pow_succ]; ring
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have hA0 := hA_deg u₀
          cases n with
          | zero =>
            rw [hrem₀_zero rfl]
            simp only [MvPolynomial.totalDegree_zero, zero_add, tsub_self, zero_mul, ge_iff_le]
            exact hA0
          | succ n' =>
            simp only [Nat.add_sub_cancel] at hdeg₀ ⊢
            nlinarith
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          refine Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans ?_) ?_
          · have hgi_n : ((g i) ^ n).totalDegree ≤ n * D :=
              (totalDegree_pow_le _ n).trans (Nat.mul_le_mul_left n hgi_le)
            have hadd_eq : n * D + n * ((p - 1) * D + 1) = n * (p * D + 1) := by
              calc n * D + n * ((p - 1) * D + 1) =
                    n * (D + (p - 1) * D + 1) := by ring
                _ = n * (p * D + 1) := by
                  congr 1
                  have : D + (p - 1) * D = (1 + (p - 1)) * D := by ring
                  rw [this, Nat.add_sub_cancel' (by omega)]
            simp only [Nat.add_sub_cancel]
            omega
          · simpa [MvPolynomial.totalDegree_neg] using hR_deg u₀
  obtain ⟨rem, heq_all, _, hrem_deg⟩ := htele h le_rfl
  have hfilt_all : (Finset.univ.filter (fun u : Fin h ↦ u.1 < h)) = Finset.univ := by
    ext u; simp
  rw [hfilt_all] at heq_all
  have hE'_eq : E'.poly = ∏ u : Fin h, C u := by
    dsimp only [E', companionToUnstructured, C]
    rw [UnstructuredExtPoly.poly_def]
  obtain ⟨S_x, S_r, cx, cr, hfrob_eq, hfrob_dx, hfrob_dr⟩ :=
    frobenius_poly (p := p) (σ := σ) (τ := τ) (g i)
  refine ⟨(g i) ^ (h + 1), S_x, S_r, fun x ↦ rem * cx x, fun z ↦ rem * cr z, ?_, ?_, ?_, ?_⟩
  · rw [companionExtPoly_def, hE'_eq]
    change g i * (∏ u : Fin h, A u) = _
    rw [heq_all, hfrob_eq, mul_add, Finset.mul_sum, Finset.mul_sum, ← add_assoc]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun _ _ ↦ by dsimp only; ring
    · refine Finset.sum_congr rfl fun _ _ ↦ by dsimp only; ring
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hgi_h : ((g i) ^ (h + 1)).totalDegree ≤ (h + 1) * D :=
      (totalDegree_pow_le _ (h + 1)).trans (Nat.mul_le_mul_left (h + 1) hgi_le)
    have hE'_deg : E'.poly.totalDegree ≤ h * ((p - 1) * D + 1) := by
      rw [hE'_eq]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc ∑ u : Fin h, (C u).totalDegree
          ≤ ∑ _u : Fin h, ((p - 1) * D + 1) := Finset.sum_le_sum fun u _ ↦ hC_deg u
        _ = h * ((p - 1) * D + 1) := by simp
    have hsum_eq : (h + 1) * D + h * ((p - 1) * D + 1) = (p * h + 1) * D + h := by
      have h1 : (h + 1) * D + h * ((p - 1) * D + 1) = (D + (p - 1) * D) * h + D + h := by ring
      have h2 : D + (p - 1) * D = p * D := by
        calc D + (p - 1) * D = (1 + (p - 1)) * D := by ring
          _ = p * D := by congr 1; omega
      rw [h1, h2]; ring
    omega
  · intro x hx
    rw [mul_assoc]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hx_d := (hfrob_dx x hx).trans (Nat.mul_le_mul_left p hgi_le)
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hrem_deg
    have : h' * (p * D + 1) + (D + 1) + p * D = (p * (h' + 1) + 1) * D + (h' + 1) := by ring
    omega
  · intro z hz
    rw [mul_assoc]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hz_d := (hfrob_dr z hz).trans (Nat.mul_le_mul_left p hgi_le)
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hrem_deg
    have : h' * (p * D + 1) + (D + 1) + p * D = (p * (h' + 1) + 1) * D + (h' + 1) := by ring
    omega

private structure ChosenCompanion {p h : ℕ} {σ τ : Type*}
    (levels : List (List (ExtensionBlock p σ τ h)))
    (E : MvPolynomial (σ ⊕ τ) (ZMod p)) where
  t : ℕ
  ht : t < levels.length
  ib : ℕ
  hib : ib < (levels[t]).length
  i : Fin ((levels[t])[ib]).arity
  eq : companionExtPoly ((levels[t])[ib]).g ((levels[t])[ib]).extVar i = E

private lemma mem_foldr_union_local {α : Type*} [DecidableEq α] {l : List (Finset α)} {x : α} :
    x ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, x ∈ s := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

private structure ActiveDecomp (p : ℕ) (σ τ : Type*)
    (E'_set : Finset (MvPolynomial (σ ⊕ τ) (ZMod p)))
    (cE E : MvPolynomial (σ ⊕ τ) (ZMod p)) (bound : ℕ) where
  E' : MvPolynomial (σ ⊕ τ) (ZMod p)
  cofE : MvPolynomial (σ ⊕ τ) (ZMod p)
  S_x : Finset σ
  S_r : Finset τ
  cx : σ → MvPolynomial (σ ⊕ τ) (ZMod p)
  cr : τ → MvPolynomial (σ ⊕ τ) (ZMod p)
  E'_mem : E' ∈ E'_set
  eq : cE * E =
    cofE * E' +
    (∑ x ∈ S_x, cx x * booleanAxiom (Sum.inl x)) +
    (∑ z ∈ S_r, cr z * fieldAxiom p (Sum.inr z))
  deg_E' : (cofE * E').totalDegree ≤ bound
  deg_x : ∀ x ∈ S_x, (cx x * booleanAxiom (Sum.inl x)).totalDegree ≤ bound
  deg_r : ∀ z ∈ S_r, (cr z * fieldAxiom p (Sum.inr z)).totalDegree ≤ bound

/-- Corollary 2.6: if a system `F` containing the Boolean axioms $x^2 - x$
admits an `ENSRefutation` $(h, \mathcal{E}, L)$ of degree $d$ whose extension set size
$S := |\mathcal{E}|$ satisfies $S < e^{h / p}$ (`hcard_lt`), then `F` admits a `UENSRefutation`
$(h, \mathcal{E}', L')$ of the **same** accuracy $h$ and degree $O(p d)$
(specifically $\le (p + 3) d$). The extra size condition $S < e^{h / p}$ is necessary at fixed
accuracy $h$ because the `UENS` definition (`main.tex:337–341`) requires
$|\mathcal{E}'| < e^{h / p}$; see `errata_ens_to_uens_hcard_obstruction` and
`errata_ens_to_uens_requires_card_bound`. -/
theorem ens_to_uens_simulation {p : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (hbool : HasBooleanAxioms F)
    (pf : ENSRefutation p τ F)
    (hcard_lt : (pf.extCard : ℝ) < Real.exp ((pf.accuracy : ℝ) / (p : ℝ))) :
    ∃ pf' : UENSRefutation p τ F,
      pf'.accuracy = pf.accuracy ∧ pf'.degree ≤ (p + 3) * pf.degree := by
  classical
  let d := pf.degree
  let h := pf.accuracy
  let F' : Finset (MvPolynomial (σ ⊕ τ) (ZMod p)) := F.image (MvPolynomial.rename Sum.inl)
  let E_all : Finset (MvPolynomial (σ ⊕ τ) (ZMod p)) := levelsPolys pf.levels
  let R_vars : Finset τ := levelsExtVars pf.levels
  let R_ax : Finset (MvPolynomial (σ ⊕ τ) (ZMod p)) := extFieldAxioms p R_vars
  have hlevelsPolys_eq : levelsPolys pf.levels =
      let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
      (pf.levels.flatten.map ExtensionBlock.polys).foldr (· ∪ ·) ∅ := rfl
  have hlevelsExtVars_eq : levelsExtVars pf.levels =
      let _ := Classical.decEq τ
      (pf.levels.flatten.map ExtensionBlock.usedExtVars).foldr (· ∪ ·) ∅ := rfl
  have hmem_E : ∀ E ∈ E_all, Nonempty (ChosenCompanion pf.levels E) := by
    intro E hE
    have hE' : E ∈
        let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
        ((pf.levels.flatten.map ExtensionBlock.polys).foldr (· ∪ ·) ∅) := by
      dsimp only [E_all] at hE
      rwa [hlevelsPolys_eq] at hE
    obtain ⟨s, hs, hEs⟩ :=
      (@mem_foldr_union_local _ (Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))) _ _).mp hE'
    obtain ⟨B, hBmem, rfl⟩ := List.mem_map.mp hs
    obtain ⟨lvl, hlvl, hBlvl⟩ := List.mem_flatten.mp hBmem
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hlvl
    obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hBlvl
    obtain ⟨i, rfl⟩ := ((pf.levels[t])[ib]).mem_polys_iff.mp hEs
    exact ⟨⟨t, ht, ib, hib, i, rfl⟩⟩
  have hfresh_blk : ∀ (t : ℕ) (ht : t < pf.levels.length)
      (ib : ℕ) (hib : ib < (pf.levels[t]).length)
      (u : Fin h) (j k : Fin ((pf.levels[t])[ib]).arity),
      Sum.inr (((pf.levels[t])[ib]).extVar u j) ∉ (((pf.levels[t])[ib]).g k).vars := by
    intro t ht ib hib u j k hmem
    obtain ⟨s, hs, ib', hib', hr_in⟩ := pf.stratified.2 t ht ib hib k _ hmem
    have hdisj := pf.stratified.1 t ht s (hs.trans ht) ib hib ib' hib'
      (by intro heq; have := (Prod.mk.inj heq).1; omega)
    exact Finset.disjoint_left.mp hdisj
      (((pf.levels[t])[ib]).mem_usedExtVars_iff.mpr ⟨u, j, rfl⟩) hr_in
  let E_active : Finset (MvPolynomial (σ ⊕ τ) (ZMod p)) :=
    E_all.filter fun E ↦ pf.refutation.coeff E ≠ 0 ∧ E ≠ 0
  let mkU (E : MvPolynomial (σ ⊕ τ) (ZMod p)) (hE : E ∈ E_all) :
      UnstructuredExtPoly p σ τ h :=
    let c := Classical.choice (hmem_E E hE)
    companionToUnstructured ((pf.levels[c.t]'c.ht)[c.ib]'c.hib).g
      ((pf.levels[c.t]'c.ht)[c.ib]'c.hib).extVar
      ((pf.levels[c.t]'c.ht)[c.ib]'c.hib).extVar_injective
      (hfresh_blk c.t c.ht c.ib c.hib) c.i
  let extPolys : List (UnstructuredExtPoly p σ τ h) :=
    E_active.toList.attach.map fun pE ↦
      mkU pE.1 (Finset.mem_filter.mp (Finset.mem_toList.mp pE.2)).1
  let E'_set : Finset (MvPolynomial (σ ⊕ τ) (ZMod p)) :=
    (extPolys.map UnstructuredExtPoly.poly).toFinset
  have hblk_used_sub : ∀ (s : ℕ) (hs : s < pf.levels.length)
      (ib' : ℕ) (hib' : ib' < (pf.levels[s]).length),
      ((pf.levels[s])[ib']).usedExtVars ⊆ R_vars := by
    intro s hs ib' hib' r hr
    have hB_mem : (pf.levels[s])[ib'] ∈ pf.levels.flatten :=
      List.mem_flatten.mpr ⟨pf.levels[s], List.getElem_mem hs, List.getElem_mem hib'⟩
    dsimp only [R_vars]
    rw [hlevelsExtVars_eq]
    exact mem_foldr_union_local.mpr ⟨_, List.mem_map.mpr ⟨_, hB_mem, rfl⟩, hr⟩
  have hR_vars_sub : ∀ U ∈ extPolys, U.allExtVars ⊆ R_vars := by
    intro U hU
    obtain ⟨⟨E, hE⟩, _, rfl⟩ := List.mem_map.mp hU
    have hE_all := (Finset.mem_filter.mp (Finset.mem_toList.mp hE)).1
    let c := Classical.choice (hmem_E E hE_all)
    have hct := c.ht; have hcib := c.hib
    let B := (pf.levels[c.t]'hct)[c.ib]'hcib
    intro r hr
    rcases Finset.mem_union.mp hr with h_ext | h_g
    · obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp h_ext
      dsimp only [mkU, companionToUnstructured] at hu_eq
      exact hblk_used_sub c.t hct c.ib hcib (B.mem_usedExtVars_iff.mpr ⟨u, c.i, hu_eq⟩)
    · obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp h_g
      obtain ⟨z, hz_vars, hz_r⟩ := Finset.mem_biUnion.mp hu
      cases z with
      | inl _ => simp at hz_r
      | inr r' =>
        simp only [Finset.mem_singleton] at hz_r; subst hz_r
        dsimp only [mkU, companionToUnstructured] at hz_vars
        have hz_vars' : Sum.inr r ∈
            ((B.g c.i) ^ (p - 2) *
              (1 - ∑ j ∈ Finset.univ.erase c.i,
                MvPolynomial.X (Sum.inr (B.extVar u j)) * B.g j)).vars := hz_vars
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hz_vars') with hgi | hrest
        · obtain ⟨s, hs, ib', hib', hr_in⟩ :=
            pf.stratified.2 c.t hct c.ib hcib c.i r (MvPolynomial.vars_pow _ _ hgi)
          exact hblk_used_sub s (hs.trans hct) ib' hib' hr_in
        · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := 1) hrest) with h1 | hsum
          · rw [MvPolynomial.vars_one] at h1; exact False.elim (Finset.notMem_empty _ h1)
          · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hsum)
            rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hj) with hX | hgj
            · rw [MvPolynomial.vars_X, Finset.mem_singleton, Sum.inr.injEq] at hX
              exact hblk_used_sub c.t hct c.ib hcib (B.mem_usedExtVars_iff.mpr ⟨u, j, hX.symm⟩)
            · obtain ⟨s, hs, ib', hib', hr_in⟩ := pf.stratified.2 c.t hct c.ib hcib j r hgj
              exact hblk_used_sub s (hs.trans hct) ib' hib' hr_in
  have hcard_bound : (E'_set.card : ℝ) < Real.exp ((h : ℝ) / (p : ℝ)) := by
    have hle : E'_set.card ≤ pf.extCard := by
      calc E'_set.card ≤ (extPolys.map UnstructuredExtPoly.poly).length := List.toFinset_card_le _
        _ = E_active.card := by simp [extPolys]
        _ ≤ E_all.card := Finset.card_filter_le _ _
        _ = pf.extCard := rfl
    exact lt_of_le_of_lt (Nat.cast_le.mpr hle) hcard_lt
  have hdecomp : ∀ E ∈ E_active,
      Nonempty (ActiveDecomp p σ τ E'_set (pf.refutation.coeff E) E ((p + 3) * d)) := by
    intro E hE_act
    obtain ⟨hE_all, hcE_ne, hE_ne⟩ := Finset.mem_filter.mp hE_act
    let c := Classical.choice (hmem_E E hE_all)
    have hct := c.ht; have hcib := c.hib
    let B := (pf.levels[c.t]'hct)[c.ib]'hcib
    have hgi_ne : B.g c.i ≠ 0 := by
      intro h0
      apply hE_ne
      rw [← c.eq, companionExtPoly_def, h0, zero_mul]
    have hE_in_supp : E ∈ F' ∪ E_all ∪ R_ax :=
      Finset.mem_union_left _ (Finset.mem_union_right _ hE_all)
    have hcEE_deg : (pf.refutation.coeff E * E).totalDegree ≤ d :=
      pf.refutation.totalDegree_coeff_mul_le (by convert hE_in_supp)
    have hcEE_sum_deg : (pf.refutation.coeff E).totalDegree + E.totalDegree ≤ d := by
      rwa [← MvPolynomial.totalDegree_mul_of_isDomain hcE_ne hE_ne]
    let D := Finset.univ.sup fun j : Fin B.arity ↦ (B.g j).totalDegree
    have hE_deg_eq : E.totalDegree = (B.g c.i).totalDegree + h * (1 + D) :=
      (congrArg MvPolynomial.totalDegree c.eq.symm).trans
        (totalDegree_companionExtPoly_eq B.extVar_injective (hfresh_blk c.t hct c.ib hcib) hgi_ne)
    have hh1D_le : h * (1 + D) ≤ E.totalDegree := by omega
    have h1 : 1 ≤ h := pf.one_le_accuracy
    have hD_le_E : D ≤ E.totalDegree := by nlinarith
    have hh_le_E : h ≤ E.totalDegree := by nlinarith
    have hhD_le_E : h * D ≤ E.totalDegree := by nlinarith
    have hsim_bound : (p * h + 1) * D + h ≤ (p + 2) * E.totalDegree := by
      have hp2 : 2 ≤ p := (Fact.out (p := p.Prime)).two_le
      have hmul : p * (h * D) ≤ p * E.totalDegree := Nat.mul_le_mul_left p hhD_le_E
      have hexp : (p * h + 1) * D + h = p * (h * D) + D + h := by
        rw [add_mul, one_mul, Nat.mul_assoc]
      nlinarith
    obtain ⟨cof₀, S_x, S_r, cx₀, cr₀, hsim_eq, hsim_E', hsim_x, hsim_r⟩ :=
      companion_to_unstructured_simulation pf.one_le_accuracy B.g B.extVar B.extVar_injective
        (hfresh_blk c.t hct c.ib hcib) c.i
    let U := mkU E hE_all
    have hU_mem : U ∈ extPolys := List.mem_map.mpr
      ⟨⟨E, Finset.mem_toList.mpr hE_act⟩, List.mem_attach _ _, rfl⟩
    have hU_poly_mem : U.poly ∈ E'_set := List.mem_toFinset.mpr (List.mem_map.mpr ⟨U, hU_mem, rfl⟩)
    let cE := pf.refutation.coeff E
    have hle_cE : cE.totalDegree ≤ d := le_trans (Nat.le_add_right _ _) hcEE_sum_deg
    have hle_E : E.totalDegree ≤ d - cE.totalDegree :=
      Nat.le_sub_of_add_le (by dsimp only [cE]; omega)
    refine ⟨{
      E' := U.poly
      cofE := cE * cof₀
      S_x := S_x
      S_r := S_r
      cx := fun x ↦ cE * cx₀ x
      cr := fun z ↦ cE * cr₀ z
      E'_mem := hU_poly_mem
      eq := by
        have heq_mul : cE * E = cE * companionExtPoly B.g B.extVar c.i :=
          congrArg (cE * ·) c.eq.symm
        rw [heq_mul, hsim_eq, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · congr 1
          · ring
          · refine Finset.sum_congr rfl fun _ _ ↦ by ring
        · refine Finset.sum_congr rfl fun _ _ ↦ by ring
      deg_E' := by
        rw [mul_assoc]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1_deg : (cof₀ * U.poly).totalDegree ≤ (p + 2) * E.totalDegree :=
          hsim_E'.trans hsim_bound
        have hmul2 : (p + 2) * E.totalDegree ≤ (p + 2) * (d - cE.totalDegree) :=
          Nat.mul_le_mul_left (p + 2) hle_E
        nlinarith
      deg_x := fun x hx ↦ by
        rw [mul_assoc]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1_deg := (hsim_x x hx).trans hsim_bound
        have hmul2 : (p + 2) * E.totalDegree ≤ (p + 2) * (d - cE.totalDegree) :=
          Nat.mul_le_mul_left (p + 2) hle_E
        nlinarith
      deg_r := fun z hz ↦ by
        rw [mul_assoc]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1_deg := (hsim_r z hz).trans hsim_bound
        have hmul2 : (p + 2) * E.totalDegree ≤ (p + 2) * (d - cE.totalDegree) :=
          Nat.mul_le_mul_left (p + 2) hle_E
        nlinarith
    }⟩
  let dc (E : MvPolynomial (σ ⊕ τ) (ZMod p)) (hE : E ∈ E_active) :
      ActiveDecomp p σ τ E'_set (pf.refutation.coeff E) E ((p + 3) * d) :=
    Classical.choice (hdecomp E hE)
  let extVars' : Finset τ :=
    R_vars ∪ E_active.attach.biUnion fun ⟨E, hE⟩ ↦ (dc E hE).S_r
  let R_ax' : Finset (MvPolynomial (σ ⊕ τ) (ZMod p)) := extFieldAxioms p extVars'
  let G' : Finset (MvPolynomial (σ ⊕ τ) (ZMod p)) :=
    let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
    F.image (MvPolynomial.rename Sum.inl) ∪
      (extPolys.map UnstructuredExtPoly.poly).toFinset ∪ extFieldAxioms p extVars'
  let U_supp : Finset (MvPolynomial (σ ⊕ τ) (ZMod p)) := F' ∪ E_all ∪ R_ax
  have hbool_in_F' : ∀ x : σ, booleanAxiom (Sum.inl x) ∈ F' := fun x ↦ by
    refine Finset.mem_image.mpr ⟨booleanAxiom x, hbool x, ?_⟩
    simp [booleanAxiom_def]
  have hRax_sub : R_ax ⊆ R_ax' := fun q hq ↦ by
    obtain ⟨r, hr, rfl⟩ := mem_extFieldAxioms_iff.mp hq
    exact mem_extFieldAxioms_iff.mpr ⟨r, Finset.mem_union_left _ hr, rfl⟩
  let termOf (f : MvPolynomial (σ ⊕ τ) (ZMod p)) (q : MvPolynomial (σ ⊕ τ) (ZMod p)) :
      MvPolynomial (σ ⊕ τ) (ZMod p) :=
    if f ∈ F' then
      if q = f then pf.refutation.coeff f else 0
    else if _ : f ∈ E_all then
      if hAct : f ∈ E_active then
        (if q = (dc f hAct).E' then (dc f hAct).cofE else 0) +
        (∑ x ∈ (dc f hAct).S_x, if q = booleanAxiom (Sum.inl x) then (dc f hAct).cx x else 0) +
        (∑ z ∈ (dc f hAct).S_r, if q = fieldAxiom p (Sum.inr z) then (dc f hAct).cr z else 0)
      else 0
    else
      if q = f then pf.refutation.coeff f else 0
  have hterm_sum : ∀ f ∈ U_supp,
      ∑ q ∈ G', termOf f q * q = pf.refutation.coeff f * f := by
    intro f hf
    dsimp only [termOf]
    split_ifs with hF hE hAct
    · have hfG : f ∈ G' := by
        have : f ∈ F' ∪ E'_set ∪ R_ax' := Finset.mem_union_left _ (Finset.mem_union_left _ hF)
        convert this
      simp [Finset.sum_ite_eq', hfG]
    · have hE'_G : (dc f hAct).E' ∈ G' := by
        have : (dc f hAct).E' ∈ F' ∪ E'_set ∪ R_ax' :=
          Finset.mem_union_left _ (Finset.mem_union_right _ (dc f hAct).E'_mem)
        convert this
      simp_rw [add_mul, Finset.sum_add_distrib]
      have h1 : (∑ q ∈ G', (if q = (dc f hAct).E' then (dc f hAct).cofE else 0) * q) =
          (dc f hAct).cofE * (dc f hAct).E' := by
        simp [Finset.sum_ite_eq', hE'_G]
      have h2 : (∑ q ∈ G', (∑ x ∈ (dc f hAct).S_x,
            if q = booleanAxiom (Sum.inl x) then (dc f hAct).cx x else 0) * q) =
          ∑ x ∈ (dc f hAct).S_x, (dc f hAct).cx x * booleanAxiom (Sum.inl x) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hxG : booleanAxiom (Sum.inl x) ∈ G' := by
          have : booleanAxiom (Sum.inl x) ∈ F' ∪ E'_set ∪ R_ax' :=
            Finset.mem_union_left _ (Finset.mem_union_left _ (hbool_in_F' x))
          convert this
        simp [Finset.sum_ite_eq', hxG]
      have h3 : (∑ q ∈ G', (∑ z ∈ (dc f hAct).S_r,
            if q = fieldAxiom p (Sum.inr z) then (dc f hAct).cr z else 0) * q) =
          ∑ z ∈ (dc f hAct).S_r, (dc f hAct).cr z * fieldAxiom p (Sum.inr z) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hz_ext : z ∈ extVars' := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨⟨f, hAct⟩, Finset.mem_attach _ _, hz⟩)
        have hzG : fieldAxiom p (Sum.inr z) ∈ G' := by
          have : fieldAxiom p (Sum.inr z) ∈ F' ∪ E'_set ∪ R_ax' :=
            Finset.mem_union_right _ (mem_extFieldAxioms_iff.mpr ⟨z, hz_ext, rfl⟩)
          convert this
        simp [Finset.sum_ite_eq', hzG]
      rw [h1, h2, h3, ← (dc f hAct).eq]
    · have hzero : pf.refutation.coeff f = 0 ∨ f = 0 := by
        by_contra hboth; push Not at hboth
        exact hAct (Finset.mem_filter.mpr ⟨hE, hboth.1, hboth.2⟩)
      simp only [zero_mul, Finset.sum_const_zero]
      rcases hzero with h0 | h0 <;> simp [h0]
    · have hfR : f ∈ R_ax := by
        rcases Finset.mem_union.mp hf with hFE | hR
        · rcases Finset.mem_union.mp hFE with hF' | hE'
          · exact False.elim (hF hF')
          · exact False.elim (hE hE')
        · exact hR
      have hfG : f ∈ G' := by
        have : f ∈ F' ∪ E'_set ∪ R_ax' := Finset.mem_union_right _ (hRax_sub hfR)
        convert this
      simp [Finset.sum_ite_eq', hfG]
  have hterm_deg : ∀ f ∈ U_supp, ∀ q : MvPolynomial (σ ⊕ τ) (ZMod p),
      (termOf f q * q).totalDegree ≤ (p + 3) * d := by
    intro f hf q
    have hfd : (pf.refutation.coeff f * f).totalDegree ≤ d :=
      pf.refutation.totalDegree_coeff_mul_le (by convert hf)
    have hd_le : d ≤ (p + 3) * d := Nat.le_mul_of_pos_left d (by omega)
    dsimp only [termOf]
    by_cases hF : f ∈ F'
    · rw [ite_eq_left hF]
      by_cases hqf : q = f
      · subst hqf; rw [ite_eq_left rfl]; exact hfd.trans hd_le
      · rw [ite_eq_right hqf, zero_mul, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
    · rw [ite_eq_right hF]
      by_cases hE : f ∈ E_all
      · rw [dite_eq_left hE]
        by_cases hAct : f ∈ E_active
        · rw [dite_eq_left hAct, add_mul, add_mul]
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le
            ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
          · by_cases hqE' : q = (dc f hAct).E'
            · subst hqE'; rw [ite_eq_left rfl]; exact (dc f hAct).deg_E'
            · rw [ite_eq_right hqE', zero_mul, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
          · rw [Finset.sum_mul]
            refine totalDegree_finset_sum_le _ _ _ fun x hx ↦ ?_
            by_cases hqx : q = booleanAxiom (Sum.inl x)
            · subst hqx; rw [ite_eq_left rfl]; exact (dc f hAct).deg_x x hx
            · rw [ite_eq_right hqx, zero_mul, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
          · rw [Finset.sum_mul]
            refine totalDegree_finset_sum_le _ _ _ fun z hz ↦ ?_
            by_cases hqz : q = fieldAxiom p (Sum.inr z)
            · subst hqz; rw [ite_eq_left rfl]; exact (dc f hAct).deg_r z hz
            · rw [ite_eq_right hqz, zero_mul, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
        · rw [dite_eq_right hAct, zero_mul, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
      · rw [dite_eq_right hE]
        by_cases hqf : q = f
        · subst hqf; rw [ite_eq_left rfl]; exact hfd.trans hd_le
        · rw [ite_eq_right hqf, zero_mul, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  let ref' : NSRefutation G' := {
    coeff := fun q ↦ ∑ f ∈ U_supp, termOf f q
    sum_eq_one := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hcongr : (∑ f ∈ U_supp, ∑ q ∈ G', termOf f q * q) =
          ∑ f ∈ U_supp, pf.refutation.coeff f * f :=
        Finset.sum_congr rfl fun f hf ↦ hterm_sum f hf
      rw [hcongr]
      convert pf.refutation.sum_eq_one
  }
  have href_deg : ref'.degree ≤ (p + 3) * d := by
    rw [NSRefutation.degree_le_iff]
    intro q _
    dsimp only [ref']
    rw [Finset.sum_mul]
    exact totalDegree_finset_sum_le _ _ _ fun f hf ↦ hterm_deg f hf q
  refine ⟨{
    accuracy := h
    one_le_accuracy := pf.one_le_accuracy
    extPolys := extPolys
    extVars := extVars'
    extVars_superset := fun U hU ↦ (hR_vars_sub U hU).trans Finset.subset_union_left
    card_lt_exp := by convert hcard_bound
    refutation := ref'
  }, rfl, href_deg⟩

end SimulationAndCorollary

section ErrataCounterexample

/-- Compiling counterexample for the earlier-draft generator typo (`arXiv:2301.10617v3`,
Section 2, Lemma 2.5, `main.tex:345–353`; corrected in `v3` at `main.tex:350`):
an earlier draft printed the generating set as "$E_{i,\overline{g}}$, $x^2 - x$ for all $x$ and
$r^p - r$ for all $r$" (writing $E_{i,\overline{g}}$ instead of $E'_{i,\overline{g}}$). For
$p = 2$, $h = 1$, $m = 1$, $g_0 = x$, and $E_{0,g} = x(1 - r x)$, the unstructured polynomial
$E'_{0,g} = 1 - r$ evaluates to $1$ at $(x, r) = (0, 0)$, whereas $E_{0,g}$, $x^2 - x$, and
$r^2 - r$ all evaluate to $0$, proving that $E'_{0,g}$ does not lie in the ideal generated by
$\{E_{0,g}, x^2 - x, r^2 - r\}$. -/
theorem errata_1_unstructured_generator_typo :
    let g : Fin 1 → MvPolynomial (Fin 1 ⊕ Fin 1) (ZMod 2) := fun _ ↦ MvPolynomial.X (Sum.inl 0)
    let r : Fin 1 → Fin 1 → Fin 1 := fun _ _ ↦ 0
    let E : MvPolynomial (Fin 1 ⊕ Fin 1) (ZMod 2) := companionExtPoly g r 0
    let E' : MvPolynomial (Fin 1 ⊕ Fin 1) (ZMod 2) :=
      (companionToUnstructured (p := 2) g r
        (fun {_ _ _ _} _ ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩)
        (fun _ _ _ ↦ by simp [g]) 0).poly
    let v : Fin 1 ⊕ Fin 1 → ZMod 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 0)
    MvPolynomial.eval v E = 0 ∧
    MvPolynomial.eval v (booleanAxiom (Sum.inl (0 : Fin 1))) = 0 ∧
    MvPolynomial.eval v (fieldAxiom 2 (Sum.inr (0 : Fin 1))) = 0 ∧
    MvPolynomial.eval v E' = 1 := by
  intro g r E E' v
  dsimp only [E, E', companionToUnstructured]
  rw [UnstructuredExtPoly.poly_def]
  simp [companionExtPoly_def, booleanAxiom_def, fieldAxiom_def, v, g, r]

/-- Witness for Corollary 2.6 (`arXiv:2301.10617v3`, `main.tex:358–362`):
fixed-accuracy `UENS` simulation requires $|\mathcal{E}| < e^{h / p}$ (`hcard_lt`). For
$p = 2$, $F = \{x_0^2 - x_0, 1\}$, there exists an `ENS`-refutation `pf` with `pf.accuracy = 1`,
`pf.degree = 0`, `pf.extCard = 2`, and $e^{1 / 2} \le |\mathcal{E}|$, whereas every
`UENS`-refutation `pf'` of `F` at accuracy $1$ has `pf'.extCard < 2` (so no
`UENS`-refutation at accuracy $1$ can preserve both extension polynomials). -/
theorem errata_ens_to_uens_hcard_obstruction :
    let F : Finset (MvPolynomial (Fin 1) (ZMod 2)) :=
      {booleanAxiom (0 : Fin 1), (1 : MvPolynomial (Fin 1) (ZMod 2))}
    HasBooleanAxioms F ∧
    (∃ pf : ENSRefutation 2 (Fin 1 × Fin 2) F,
      pf.accuracy = 1 ∧ pf.degree = 0 ∧ pf.extCard = 2 ∧
      Real.exp ((pf.accuracy : ℝ) / 2) ≤ (pf.extCard : ℝ)) ∧
    (∀ {τ' : Type*} (pf' : UENSRefutation 2 τ' F),
      pf'.accuracy = 1 → pf'.extCard < 2) := by
  classical
  intro F
  have hbool : HasBooleanAxioms F := fun x ↦ by
    rw [Fin.eq_zero x]
    exact Finset.mem_insert_self _ _
  let B : ExtensionBlock 2 (Fin 1) (Fin 1 × Fin 2) 1 :=
    { arity := 2
      g := fun i ↦ if i.1 = 0 then MvPolynomial.X (Sum.inl 0) else 1 - MvPolynomial.X (Sum.inl 0)
      extVar := fun u j ↦ (u, j)
      extVar_injective := fun _ _ _ _ h ↦ Prod.mk.inj h }
  have hstrat : AreLevelsStratified [[B]] := by
    refine ⟨?_, ?_⟩
    · intro t₁ ht₁ t₂ ht₂ ib₁ hib₁ ib₂ hib₂ hne
      simp only [List.length_singleton] at ht₁ ht₂
      have ht1 : t₁ = 0 := by omega
      have ht2 : t₂ = 0 := by omega
      subst ht1; subst ht2
      simp only [List.getElem_cons_zero, List.length_singleton] at hib₁ hib₂
      have hi1 : ib₁ = 0 := by omega
      have hi2 : ib₂ = 0 := by omega
      exact False.elim (hne (Prod.ext rfl (hi1.trans hi2.symm)))
    · intro t ht ib hib k r hr
      simp only [List.length_singleton] at ht
      have ht0 : t = 0 := by omega
      subst ht0
      simp only [List.getElem_cons_zero, List.length_singleton] at hib
      have hib0 : ib = 0 := by omega
      subst hib0
      dsimp only [B] at hr
      change Sum.inr r ∈
        (if k.1 = 0 then MvPolynomial.X (Sum.inl 0) else 1 - MvPolynomial.X (Sum.inl 0)).vars at hr
      split_ifs at hr with hk
      · simp [MvPolynomial.vars_X] at hr
      · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := 1) hr) with h1 | hX
        · simp at h1
        · simp [MvPolynomial.vars_X] at hX
  let _ := Classical.decEq (MvPolynomial (Fin 1 ⊕ (Fin 1 × Fin 2)) (ZMod 2))
  have h1_mem :
      (1 : MvPolynomial (Fin 1 ⊕ (Fin 1 × Fin 2)) (ZMod 2)) ∈
        F.image (MvPolynomial.rename Sum.inl) ∪
          levelsPolys [[B]] ∪ extFieldAxioms 2 (levelsExtVars [[B]]) := by
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    refine Finset.mem_image.mpr ⟨(1 : MvPolynomial (Fin 1) (ZMod 2)), ?_, by simp⟩
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let ref :
      NSRefutation (F.image (MvPolynomial.rename Sum.inl) ∪
        levelsPolys [[B]] ∪ extFieldAxioms 2 (levelsExtVars [[B]])) :=
    { coeff := fun q ↦ if q = 1 then 1 else 0
      sum_eq_one := by
        rw [← Finset.add_sum_erase _ _ h1_mem]
        have h1_term :
            (if (1 : MvPolynomial (Fin 1 ⊕ (Fin 1 × Fin 2)) (ZMod 2)) = 1 then
              (1 : MvPolynomial (Fin 1 ⊕ (Fin 1 × Fin 2)) (ZMod 2)) else 0) * 1 = 1 := by
          simp
        have hrest :
            ∑ q ∈ (F.image (MvPolynomial.rename Sum.inl) ∪
              levelsPolys [[B]] ∪ extFieldAxioms 2 (levelsExtVars [[B]])).erase 1,
              (if q = 1 then (1 : MvPolynomial (Fin 1 ⊕ (Fin 1 × Fin 2)) (ZMod 2)) else 0) * q =
              0 := by
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          rw [ite_eq_right (Finset.mem_erase.mp hq).1, zero_mul]
        rw [h1_term, hrest, add_zero] }
  let pf : ENSRefutation 2 (Fin 1 × Fin 2) F :=
    { accuracy := 1
      one_le_accuracy := le_rfl
      levels := [[B]]
      one_le_levels := le_rfl
      stratified := hstrat
      refutation := ref }
  have hdeg0 : pf.degree = 0 := by
    refine Nat.eq_zero_of_le_zero ?_
    change ref.degree ≤ 0
    rw [NSRefutation.degree_le_iff]
    intro q _
    dsimp only [ref]
    by_cases hq : q = 1
    · rw [hq]; simp
    · simp [hq]
  have hne01 : companionExtPoly B.g B.extVar 0 ≠ companionExtPoly B.g B.extVar 1 := by
    intro heq
    have hv := congrArg (MvPolynomial.eval
      (Sum.elim (fun _ : Fin 1 ↦ (1 : ZMod 2)) (fun _ : Fin 1 × Fin 2 ↦ (0 : ZMod 2)))) heq
    simp [companionExtPoly_def, B] at hv
  have hext2 : pf.extCard = 2 := by
    change (levelsPolys [[B]]).card = 2
    have hlevels_eq : levelsPolys [[B]] =
        let _ := Classical.decEq (MvPolynomial (Fin 1 ⊕ (Fin 1 × Fin 2)) (ZMod 2))
        (([[B]] : List _).flatten.map ExtensionBlock.polys).foldr (· ∪ ·) ∅ := rfl
    have hpol : levelsPolys [[B]] =
        {companionExtPoly B.g B.extVar 0, companionExtPoly B.g B.extVar 1} := by
      ext E
      rw [hlevels_eq, List.flatten_cons, List.flatten_nil, List.append_nil, List.map_singleton,
        List.foldr_cons, List.foldr_nil]
      simp only [Finset.union_empty, ExtensionBlock.mem_polys_iff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        match i with
        | ⟨0, _⟩ => left; rfl
        | ⟨1, _⟩ => right; rfl
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [hpol, Finset.card_pair hne01]
  have hexp_lt2 : Real.exp ((1 : ℝ) / 2) < 2 := by
    have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2) < 1 := by
      calc (1 / 2 : ℝ) * Real.exp (1 / 2) < Real.exp (-1 / 2) * Real.exp (1 / 2) :=
            mul_lt_mul_of_pos_right hhalf (Real.exp_pos _)
        _ = Real.exp (-1 / 2 + 1 / 2) := (Real.exp_add _ _).symm
        _ = 1 := by norm_num
    linarith
  have hexp_le : Real.exp ((pf.accuracy : ℝ) / 2) ≤ (pf.extCard : ℝ) := by
    dsimp only [pf]
    rw [hext2]
    push_cast
    linarith [hexp_lt2]
  refine ⟨hbool, ⟨pf, rfl, hdeg0, hext2, hexp_le⟩, fun pf' hacc' ↦ ?_⟩
  have hlt' : (pf'.extCard : ℝ) < Real.exp ((pf'.accuracy : ℝ) / ((2 : ℕ) : ℝ)) := pf'.card_lt_exp
  have hlt : (pf'.extCard : ℝ) < Real.exp ((1 : ℝ) / 2) := by
    simpa [hacc'] using hlt'
  have hcast : (pf'.extCard : ℝ) < (2 : ℕ) := by
    simpa using hlt.trans hexp_lt2
  exact Nat.cast_lt.mp hcast

end ErrataCounterexample

end Papers.arxiv_2301_10617
