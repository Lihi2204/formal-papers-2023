module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Langton, Netanel Raviv, "A Generalized
   Covering Algorithm for Chained Codes", arXiv:2305.05157 (v1),
   https://arxiv.org/abs/2305.05157. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05157.GeneralizedChainedBound

/-!
# Algorithm 1 (Generalized Covering Algorithm), Complexity, Erratum, and Worked Example

This module formalizes Sections 3.2–3.3 and Appendix A of Langton and Raviv (`arXiv:2305.05157v1`):
* **Algorithm 1 (`chainedCoveringAlg`)**: Given a chained generator matrix $\Gamma$ of an
  $[n, k]_q$ linear code $C$, a basis $b_1, \ldots, b_t$ of a degree-$t$ extension field $E / F$,
  and input words $v_1, \ldots, v_t \in F^n$, the algorithm embeds $u_0 = \sum_{j=1}^t b_j v_j$,
  iterates $i = k, k-1, \ldots, 1$ picking $a_i \in E$ maximizing agreements on the new GHW
  coordinates $\{d_{i-1}, \ldots, d_i - 1\}$ and updating $u \gets u - a_i r_i$, and decomposes
  the repaired difference $u_0 - u = \sum_{j=1}^t b_j \ell_j$ into $t$ codewords of $C$.
* **Theorem 7 (`chainedCoveringAlg_mem` and `chainedCoveringAlg_support_card_le`)**: Every vector
  $\ell_j$ returned by `chainedCoveringAlg` belongs to $C$, and there is a coordinate set
  $I \subseteq \mathrm{Fin}\, n$ with $|I| \le \mu_t(C)$ containing $\mathrm{supp}(v_j - \ell_j)$
  for all $j \in \mathrm{Fin}\, t$.
* **Source Erratum Counterexample (`paperSignBugAlg_not_covering_f3`)**: Line 11 of Algorithm 1
  and the proof of Theorem 7 in `arXiv:2305.05157v1` write $u - u_0 = \sum_{j=1}^t b_j \ell_j$
  (producing $\ell_j = -\sum_{i=1}^k a_{i,j} r_i$) instead of $u_0 - u = \sum_{j=1}^t b_j \ell_j$.
  Over $\mathbb{F}_3$ with $n = k = t = 1$, $C = \mathbb{F}_3^1$, $\Gamma = [1]$, and $v_1 = (1)$,
  we prove $\mu_1(C) = 0$ while the paper's unedited sign outputs $\ell_1 = (2)$ at distance
  $1 > 0 = \mu_1(C)$.
* **Theorem 8 (`chainedCoveringAlgSteps` and `chainedCoveringAlgSteps_le`)**: Explicit arithmetic
  bit-operation step count of Algorithm 1 and its $O(n t k (\log_2 q + 1)^2)$ upper bound via the
  telescoping sum $\sum_{i=1}^k (d_i - d_{i-1}) = d_k \le n$.
* **Appendix A (`rm13ChainedMatrix` and `appendixA_worked_example_verified`)**: Concrete
  verification of the chained generator matrix $\Gamma(\mathrm{RM}_2(1, 3))$ with GHWs
  $(4, 6, 7, 8)$, bound $\mu_1 = 3$, and both covering trajectories on
  $v_0 = (1, 0, 0, 1, 1, 1, 0, 1)$ producing codewords at distance $1 \le 3$ and $3 \le 3$.
-/

public section

open TauCeti
open scoped BigOperators

namespace Papers.arxiv_2305_05157

section Algorithm1

variable {F : Type*} [Field F]
variable {E : Type*} [Field E] [Fintype E] [Algebra F E]

/-- Embed an $F$-word $x : \mathrm{Fin}\, n \to F$ coordinatewise into $E^n$. -/
private def embedWord {n : ℕ} (x : Fin n → F) : Fin n → E :=
  fun j ↦ algebraMap F E (x j)

/-- The slice of new GHW coordinates $\{d_{i-1}, \ldots, d_i - 1\} \subseteq \mathrm{Fin}\, n$
associated with row $i : \mathrm{Fin}\, (\mathrm{finrank}_F(C))$ of a chained generator matrix. -/
noncomputable def ghwInterval {n : ℕ} (C : LinearCode F (Fin n))
    (i : Fin (Module.finrank F C)) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦
    generalizedHammingWeight C i.1 ≤ j.1 ∧ j.1 < generalizedHammingWeight C (i.1 + 1)

/-- Explicit filter formula for `ghwInterval`. -/
theorem ghwInterval_def {n : ℕ} (C : LinearCode F (Fin n)) (i : Fin (Module.finrank F C)) :
    ghwInterval C i = Finset.univ.filter fun j : Fin n ↦
      generalizedHammingWeight C i.1 ≤ j.1 ∧ j.1 < generalizedHammingWeight C (i.1 + 1) := by
  unfold ghwInterval
  rfl

@[simp]
theorem mem_ghwInterval_iff {n : ℕ} {C : LinearCode F (Fin n)} {i : Fin (Module.finrank F C)}
    {j : Fin n} :
    j ∈ ghwInterval C i ↔
      generalizedHammingWeight C i.1 ≤ j.1 ∧ j.1 < generalizedHammingWeight C (i.1 + 1) := by
  simp [ghwInterval]

/-- Cardinality of `ghwInterval C i` equals $d_{i+1}(C) - d_i(C)$. -/
theorem card_ghwInterval {n : ℕ} (C : LinearCode F (Fin n)) (i : Fin (Module.finrank F C)) :
    (ghwInterval C i).card =
      generalizedHammingWeight C (i.1 + 1) - generalizedHammingWeight C i.1 := by
  have hub : generalizedHammingWeight C (i.1 + 1) ≤ n := by
    simpa using generalizedHammingWeight_le_card C (by omega : i.1 + 1 ≤ Module.finrank F C)
  let a := generalizedHammingWeight C i.1
  let b := generalizedHammingWeight C (i.1 + 1)
  have heq : ghwInterval C i =
      (Finset.Ico a b).attach.map
        ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2 hub⟩,
         fun x y hxy ↦ Subtype.ext (Fin.mk.inj hxy)⟩ := by
    ext j
    simp only [mem_ghwInterval_iff, Finset.mem_map, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨j.1, Finset.mem_Ico.mpr ⟨h1, h2⟩⟩, rfl⟩
    · rintro ⟨⟨m, hm⟩, rfl⟩
      exact Finset.mem_Ico.mp hm
  rw [heq, Finset.card_map, Finset.card_attach, Nat.card_Ico]

/-- Number of coordinates in a slice $S \subseteq \mathrm{Fin}\, n$ where $u_j - a \cdot r_j = 0$
(Line 6 of Algorithm 1), using classical decidability on $E$. -/
noncomputable def agreementCount {n : ℕ} (S : Finset (Fin n))
    (u : Fin n → E) (r : Fin n → F) (a : E) : ℕ :=
  by
    classical
    exact (S.filter fun j ↦ u j - a * algebraMap F E (r j) = 0).card

/-- Choose a scalar $a \in E$ maximizing `agreementCount S u r a` (Line 6 of Algorithm 1). -/
noncomputable def bestScalar {n : ℕ}
    (S : Finset (Fin n)) (u : Fin n → E) (r : Fin n → F) : E :=
  Classical.choose
    (Finset.exists_max_image Finset.univ (agreementCount S u r) ⟨0, Finset.mem_univ 0⟩)

/-- Optimality of `bestScalar`: every $a' \in E$ achieves at most as many agreements on $S$ as
`bestScalar S u r`. -/
theorem agreementCount_le_bestScalar {n : ℕ}
    (S : Finset (Fin n)) (u : Fin n → E) (r : Fin n → F) (a' : E) :
    agreementCount S u r a' ≤ agreementCount S u r (bestScalar S u r) := by
  have hspec := Classical.choose_spec
    (Finset.exists_max_image Finset.univ (agreementCount S u r) ⟨0, Finset.mem_univ 0⟩)
  exact hspec.2 a' (Finset.mem_univ a')

/-- **Pigeonhole lower bound for `bestScalar`**: if $r_j \ne 0$ for every $j \in S$, then
`bestScalar S u r` zeroes out at least $\lceil |S| / |E| \rceil$ entries of $u - a r$ on $S$. -/
theorem ceil_div_le_agreementCount_bestScalar {n : ℕ}
    {S : Finset (Fin n)} {u : Fin n → E} {r : Fin n → F}
    (hr : ∀ j ∈ S, r j ≠ 0) :
    (S.card + Fintype.card E - 1) / Fintype.card E ≤
      agreementCount S u r (bestScalar S u r) := by
  classical
  let q := Fintype.card E
  have hq_pos : 0 < q := Fintype.card_pos
  let f : Fin n → E := fun j ↦ u j * (algebraMap F E (r j))⁻¹
  have hsum : ∑ a : E, (S.filter fun j ↦ f j = a).card = S.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext j
      simp
    · intro a _ b _ hab
      exact Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ hab
        ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
  obtain ⟨a, _, ha_max⟩ :=
    Finset.exists_max_image Finset.univ
      (fun a : E ↦ (S.filter fun j ↦ f j = a).card) Finset.univ_nonempty
  set cnt := (S.filter fun j ↦ f j = a).card
  have hbound : S.card ≤ cnt * q := by
    calc
      S.card = ∑ b : E, (S.filter fun j ↦ f j = b).card := hsum.symm
      _ ≤ ∑ _b : E, cnt := Finset.sum_le_sum fun b hb ↦ ha_max b hb
      _ = cnt * q := by simp [q, smul_eq_mul, mul_comm]
  have hceil : (S.card + q - 1) / q ≤ cnt := by
    rw [Nat.div_le_iff_le_mul hq_pos]
    omega
  have ha_le : cnt ≤ agreementCount S u r a := by
    unfold agreementCount
    refine Finset.card_le_card fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, ?_⟩
    have hrj : algebraMap F E (r j) ≠ 0 := by simpa using hr j hj.1
    have hrat : u j * (algebraMap F E (r j))⁻¹ = a := hj.2
    have hu : u j = a * algebraMap F E (r j) := by
      calc
        u j = u j * (algebraMap F E (r j))⁻¹ * algebraMap F E (r j) := by
          rw [inv_mul_cancel_right₀ hrj]
        _ = a * algebraMap F E (r j) := by rw [hrat]
    rw [hu, sub_self]
  have hbest := agreementCount_le_bestScalar S u r a
  change (S.card + q - 1) / q ≤ _
  omega

/-- Recursive downward loop over the first $m$ rows ($m \le k = \mathrm{finrank}_F(C)$) of
$\Gamma$: starting at $u$, subtract `bestScalar` multiples of rows $m - 1, m - 2, \ldots, 0$ in
order, returning both the residual vector $u_{\mathrm{end}} \in E^n$ and the chosen scalar
coefficients $a : \mathrm{Fin}\, k \to E$. -/
noncomputable def chainedCoveringLoop {n : ℕ} (C : LinearCode F (Fin n))
    (Γ : Matrix (Fin (Module.finrank F C)) (Fin n) F) :
    ∀ m : ℕ, m ≤ Module.finrank F C → (Fin n → E) →
      (Fin n → E) × (Fin (Module.finrank F C) → E)
  | 0, _, u => (u, 0)
  | m + 1, hm, u =>
      let idx : Fin (Module.finrank F C) := ⟨m, hm⟩
      let a_m : E := bestScalar (ghwInterval C idx) u (Γ idx)
      let u' : Fin n → E := u - a_m • embedWord (Γ idx)
      let recRes := chainedCoveringLoop C Γ m (Nat.le_of_succ_le hm) u'
      (recRes.1, Function.update recRes.2 idx a_m)

/-- Monotonicity helper $d_m(C) \le d_{m+1}(C)$ for $m + 1 \le \mathrm{finrank}_F(C)$. -/
private theorem ghw_le_succ {n : ℕ} (C : LinearCode F (Fin n)) {m : ℕ}
    (hm : m + 1 ≤ Module.finrank F C) :
    generalizedHammingWeight C m ≤ generalizedHammingWeight C (m + 1) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · exact le_of_lt (generalizedHammingWeight_strictMonoOn C (Nat.lt_succ_self m) hm)

/-- Strict positivity and monotonicity helper $d_m(C) < d_{m+1}(C)$ for
$m + 1 \le \mathrm{finrank}_F(C)$. -/
private theorem ghw_lt_succ {n : ℕ} (C : LinearCode F (Fin n)) {m : ℕ}
    (hm : m + 1 ≤ Module.finrank F C) :
    generalizedHammingWeight C m < generalizedHammingWeight C (m + 1) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [generalizedHammingWeight_zero]
    have h1 : 1 ≤ Module.finrank F C := by omega
    obtain ⟨D, _, hdimD, hsuppD⟩ := exists_subcode_ncard_subcodeSupport_eq C h1
    rw [← hsuppD]
    have hne_bot : D ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hdimD; omega
    obtain ⟨x, hxD, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    obtain ⟨j, hj⟩ : ∃ j : Fin n, x j ≠ 0 := Function.ne_iff.mp hx0
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨j, mem_subcodeSupport.mpr ⟨x, hxD, hj⟩⟩
  · exact generalizedHammingWeight_strictMonoOn C (Nat.lt_succ_self m) hm

/-- Telescoping sum $\sum_{r=0}^{m-1} (d_{r+1}(C) - d_r(C)) = d_m(C)$ for
$m \le \mathrm{finrank}_F(C)$. -/
private theorem sum_ghw_diff_eq {n : ℕ} (C : LinearCode F (Fin n)) :
    ∀ {m : ℕ}, m ≤ Module.finrank F C →
      ∑ r ∈ Finset.range m,
        (generalizedHammingWeight C (r + 1) - generalizedHammingWeight C r) =
      generalizedHammingWeight C m
  | 0, _ => by simp [generalizedHammingWeight_zero]
  | m + 1, hm => by
      have hle := ghw_le_succ C hm
      rw [Finset.sum_range_succ, sum_ghw_diff_eq C (Nat.le_of_succ_le hm)]
      omega

/-- Support invariant of `chainedCoveringLoop`: if $\Gamma$ is a chained generator matrix of $C$,
then the loop over the top $m$ rows does not modify $u$ on any coordinate $\ge d_m(C)$. -/
private theorem chainedCoveringLoop_eq_of_ge {n : ℕ} {C : LinearCode F (Fin n)}
    {Γ : Matrix (Fin (Module.finrank F C)) (Fin n) F} (hΓ : IsChainedGeneratorMatrix C Γ) :
    ∀ (m : ℕ) (hm : m ≤ Module.finrank F C) (u : Fin n → E) (j : Fin n),
      generalizedHammingWeight C m ≤ j.1 →
      (chainedCoveringLoop (E := E) C Γ m hm u).1 j = u j
  | 0, _, _, _, _ => rfl
  | m + 1, hm, u, j, hj => by
      let idx : Fin (Module.finrank F C) := ⟨m, hm⟩
      let a_m : E := bestScalar (ghwInterval C idx) u (Γ idx)
      let u' : Fin n → E := u - a_m • embedWord (Γ idx)
      have hm_le := ghw_le_succ C hm
      have hij : (chainedCoveringLoop (E := E) C Γ (m + 1) hm u).1 j =
          (chainedCoveringLoop (E := E) C Γ m (Nat.le_of_succ_le hm) u').1 j := rfl
      rw [hij, chainedCoveringLoop_eq_of_ge hΓ m (Nat.le_of_succ_le hm) u' j (hm_le.trans hj)]
      have hzero : Γ idx j = 0 := hΓ.2.2.2 idx j hj
      simp [u', embedWord, hzero]

/-- Coefficient support invariant of `chainedCoveringLoop`: indices $\ge m$ have zero
coefficient. -/
private theorem chainedCoveringLoop_snd_eq_zero_of_ge {n : ℕ} (C : LinearCode F (Fin n))
    (Γ : Matrix (Fin (Module.finrank F C)) (Fin n) F) :
    ∀ (m : ℕ) (hm : m ≤ Module.finrank F C) (u : Fin n → E) (i : Fin (Module.finrank F C)),
      m ≤ i.1 → (chainedCoveringLoop (E := E) C Γ m hm u).2 i = 0
  | 0, _, _, _, _ => rfl
  | m + 1, hm, u, i, hi => by
      dsimp only [chainedCoveringLoop]
      have hne : i ≠ ⟨m, hm⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [Function.update_of_ne hne]
      exact chainedCoveringLoop_snd_eq_zero_of_ge C Γ m (Nat.le_of_succ_le hm) _ i (by omega)

/-- Algebraic invariant of `chainedCoveringLoop`:
$u - u_{\mathrm{end}} = \sum_{i : \mathrm{Fin}\, k} a_i r_i$. -/
private theorem chainedCoveringLoop_sub_eq_sum {n : ℕ} (C : LinearCode F (Fin n))
    (Γ : Matrix (Fin (Module.finrank F C)) (Fin n) F) :
    ∀ (m : ℕ) (hm : m ≤ Module.finrank F C) (u : Fin n → E),
      u - (chainedCoveringLoop (E := E) C Γ m hm u).1 =
        ∑ i : Fin (Module.finrank F C),
          (chainedCoveringLoop (E := E) C Γ m hm u).2 i • embedWord (Γ i)
  | 0, _, u => by
      simp [chainedCoveringLoop]
  | m + 1, hm, u => by
      let idx : Fin (Module.finrank F C) := ⟨m, hm⟩
      let a_m : E := bestScalar (ghwInterval C idx) u (Γ idx)
      let u' : Fin n → E := u - a_m • embedWord (Γ idx)
      let recRes := chainedCoveringLoop (E := E) C Γ m (Nat.le_of_succ_le hm) u'
      have hfst : (chainedCoveringLoop (E := E) C Γ (m + 1) hm u).1 = recRes.1 := rfl
      have hsnd : (chainedCoveringLoop (E := E) C Γ (m + 1) hm u).2 =
          Function.update recRes.2 idx a_m := rfl
      have hih : u' - recRes.1 = ∑ i, recRes.2 i • embedWord (Γ i) :=
        chainedCoveringLoop_sub_eq_sum C Γ m (Nat.le_of_succ_le hm) u'
      have hrec0 : recRes.2 idx = 0 :=
        chainedCoveringLoop_snd_eq_zero_of_ge C Γ m (Nat.le_of_succ_le hm) u' idx (le_refl m)
      rw [hfst, hsnd]
      calc
        u - recRes.1 = a_m • embedWord (Γ idx) + (u' - recRes.1) := by
          simp [u', sub_eq_add_neg, add_assoc, add_left_comm]
        _ = a_m • embedWord (Γ idx) + ∑ i, recRes.2 i • embedWord (Γ i) := by
          rw [hih]
        _ = ∑ i, Function.update recRes.2 idx a_m i • embedWord (Γ i) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx), hrec0, zero_smul,
            zero_add]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx), Function.update_self]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Elementary ceiling-division bound $(a + q - 1) / q \le a$ for $q \ge 1$. -/
private theorem ceil_div_le_self (a : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (a + q - 1) / q ≤ a := by
  rw [Nat.div_le_iff_le_mul hq]
  have : a * 1 ≤ a * q := Nat.mul_le_mul_left a hq
  omega

/-- Weight bound invariant of `chainedCoveringLoop`: the number of nonzero entries of
$u_{\mathrm{end}}$ among coordinates $< d_m(C)$ is at most
$d_m(C) - \sum_{r=0}^{m-1} \lceil (d_{r+1}(C) - d_r(C)) / |E| \rceil$. -/
private theorem chainedCoveringLoop_weight_prefix_le [DecidableEq E] {n : ℕ}
    {C : LinearCode F (Fin n)} {Γ : Matrix (Fin (Module.finrank F C)) (Fin n) F}
    (hΓ : IsChainedGeneratorMatrix C Γ) :
    ∀ (m : ℕ) (hm : m ≤ Module.finrank F C) (u : Fin n → E),
      (Finset.univ.filter fun j : Fin n ↦
        j.1 < generalizedHammingWeight C m ∧
          (chainedCoveringLoop (E := E) C Γ m hm u).1 j ≠ 0).card ≤
        generalizedHammingWeight C m -
          ∑ r ∈ Finset.range m,
            (generalizedHammingWeight C (r + 1) - generalizedHammingWeight C r +
              Fintype.card E - 1) / Fintype.card E
  | 0, _, _ => by
      simp [generalizedHammingWeight_zero]
  | m + 1, hm, u => by
      let idx : Fin (Module.finrank F C) := ⟨m, hm⟩
      let a_m : E := bestScalar (ghwInterval C idx) u (Γ idx)
      let u' : Fin n → E := u - a_m • embedWord (Γ idx)
      let u_end := (chainedCoveringLoop (E := E) C Γ (m + 1) hm u).1
      have hu_end_eq : u_end = (chainedCoveringLoop (E := E) C Γ m (Nat.le_of_succ_le hm) u').1 :=
        rfl
      have hm_lt : generalizedHammingWeight C m < generalizedHammingWeight C (m + 1) :=
        ghw_lt_succ C hm
      let P1 := Finset.univ.filter fun j : Fin n ↦
        j.1 < generalizedHammingWeight C m ∧ u_end j ≠ 0
      let P2 := (ghwInterval C idx).filter fun j : Fin n ↦ u_end j ≠ 0
      have hdisj : Disjoint P1 P2 := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have h1 := (Finset.mem_filter.mp hj1).2.1
        have h2 := (mem_ghwInterval_iff.mp (Finset.mem_filter.mp hj2).1).1
        dsimp [idx] at h2
        omega
      have hunion : (Finset.univ.filter fun j : Fin n ↦
          j.1 < generalizedHammingWeight C (m + 1) ∧ u_end j ≠ 0) = P1 ∪ P2 := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_ghwInterval_iff, P1, P2, idx]
        constructor
        · rintro ⟨hlt, hne⟩
          rcases lt_or_ge j.1 (generalizedHammingWeight C m) with hlt_m | hge_m
          · exact Or.inl ⟨hlt_m, hne⟩
          · exact Or.inr ⟨⟨hge_m, hlt⟩, hne⟩
        · rintro (⟨hlt_m, hne⟩ | ⟨⟨_, hlt⟩, hne⟩)
          · exact ⟨lt_trans hlt_m hm_lt, hne⟩
          · exact ⟨hlt, hne⟩
      have hcard_split : (Finset.univ.filter fun j : Fin n ↦
          j.1 < generalizedHammingWeight C (m + 1) ∧ u_end j ≠ 0).card =
          P1.card + P2.card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hP1 : P1.card ≤ generalizedHammingWeight C m -
          ∑ r ∈ Finset.range m,
            (generalizedHammingWeight C (r + 1) - generalizedHammingWeight C r +
              Fintype.card E - 1) / Fintype.card E := by
        simpa [P1, hu_end_eq] using
          chainedCoveringLoop_weight_prefix_le hΓ m (Nat.le_of_succ_le hm) u'
      have hP2_eq : P2 = (ghwInterval C idx).filter fun j : Fin n ↦ u' j ≠ 0 := by
        ext j
        simp only [P2, Finset.mem_filter]
        refine and_congr_right fun hj ↦ ?_
        have hge : generalizedHammingWeight C m ≤ j.1 := (mem_ghwInterval_iff.mp hj).1
        rw [hu_end_eq, chainedCoveringLoop_eq_of_ge hΓ m (Nat.le_of_succ_le hm) u' j hge]
      have hP2_compl : ((ghwInterval C idx).filter fun j : Fin n ↦ u' j ≠ 0).card +
          agreementCount (ghwInterval C idx) u (Γ idx) a_m = (ghwInterval C idx).card := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := ghwInterval C idx) (fun j : Fin n ↦ u' j ≠ 0)
        have heq2 : agreementCount (ghwInterval C idx) u (Γ idx) a_m =
            ((ghwInterval C idx).filter (fun j ↦ ¬ u' j ≠ 0)).card := by
          unfold agreementCount
          congr 1
          ext j
          simp [u', embedWord]
        rw [heq2]
        exact hpart
      have h_nz : ∀ j ∈ ghwInterval C idx, Γ idx j ≠ 0 := by
        intro j hj
        rcases mem_ghwInterval_iff.mp hj with ⟨hge, hlt⟩
        exact hΓ.apply_ne_zero idx j hge hlt
      have hpig := ceil_div_le_agreementCount_bestScalar (E := E) (u := u) h_nz
      have hcard_int := card_ghwInterval C idx
      dsimp [idx] at hcard_int
      have hP2_le : P2.card ≤
          (generalizedHammingWeight C (m + 1) - generalizedHammingWeight C m) -
            (generalizedHammingWeight C (m + 1) - generalizedHammingWeight C m +
              Fintype.card E - 1) / Fintype.card E := by
        rw [hP2_eq]
        have ha_eq : a_m = bestScalar (ghwInterval C idx) u (Γ idx) := rfl
        rw [← ha_eq, hcard_int] at hpig
        rw [hcard_int] at hP2_compl
        omega
      have hsum_prev_le : ∑ r ∈ Finset.range m,
          (generalizedHammingWeight C (r + 1) - generalizedHammingWeight C r +
            Fintype.card E - 1) / Fintype.card E ≤ generalizedHammingWeight C m := by
        calc
          ∑ r ∈ Finset.range m,
              (generalizedHammingWeight C (r + 1) - generalizedHammingWeight C r +
                Fintype.card E - 1) / Fintype.card E
            ≤ ∑ r ∈ Finset.range m,
                (generalizedHammingWeight C (r + 1) - generalizedHammingWeight C r) :=
              Finset.sum_le_sum fun r _ ↦ ceil_div_le_self _ (Fintype.card_pos (α := E))
          _ = generalizedHammingWeight C m := sum_ghw_diff_eq C (Nat.le_of_succ_le hm)
      have hterm_le := ceil_div_le_self
        (generalizedHammingWeight C (m + 1) - generalizedHammingWeight C m)
        (Fintype.card_pos (α := E))
      have hd_mono : generalizedHammingWeight C m ≤ generalizedHammingWeight C (m + 1) :=
        le_of_lt hm_lt
      have hgoal_eq : (Finset.univ.filter fun j : Fin n ↦
          j.1 < generalizedHammingWeight C (m + 1) ∧
            (chainedCoveringLoop (E := E) C Γ (m + 1) hm u).1 j ≠ 0).card =
          P1.card + P2.card := hcard_split
      rw [hgoal_eq, Finset.sum_range_succ]
      omega

/-- **Algorithm 1 (`chainedCoveringAlg`, repaired sign)**: Given a chained generator matrix $\Gamma$
of $C \le F^n$, a basis $b : \mathrm{Fin}\, t \to E$ of $E / F$, and $t$ target vectors
$v : \mathrm{Fin}\, t \to \mathrm{Fin}\, n \to F$, embed $u_0 = \sum_{s=0}^{t-1} b_s v_s \in E^n$,
run the downward greedy loop $i = k - 1, \ldots, 0$, and decompose the repaired difference
$u_0 - u_{\mathrm{end}} = \sum_{s=0}^{t-1} b_s \ell_s$ via `b.repr` to output $t$ codewords
$\ell : \mathrm{Fin}\, t \to \mathrm{Fin}\, n \to F$. -/
noncomputable def chainedCoveringAlg {n t : ℕ} (C : LinearCode F (Fin n))
    (Γ : Matrix (Fin (Module.finrank F C)) (Fin n) F) (b : Module.Basis (Fin t) F E)
    (v : Fin t → Fin n → F) : Fin t → Fin n → F :=
  let u₀ : Fin n → E := fun j ↦ ∑ s : Fin t, b s * algebraMap F E (v s j)
  let u_end : Fin n → E :=
    (chainedCoveringLoop (E := E) C Γ (Module.finrank F C) le_rfl u₀).1
  fun s j ↦ b.repr (u₀ j - u_end j) s

/-- **Theorem 7, Part 1 (`chainedCoveringAlg_mem`)**: Every word $\ell_s$ returned by
`chainedCoveringAlg` is a codeword of $C$. -/
theorem chainedCoveringAlg_mem {n t : ℕ} {C : LinearCode F (Fin n)}
    {Γ : Matrix (Fin (Module.finrank F C)) (Fin n) F} (hΓ : IsChainedGeneratorMatrix C Γ)
    (b : Module.Basis (Fin t) F E) (v : Fin t → Fin n → F) (s : Fin t) :
    chainedCoveringAlg C Γ b v s ∈ C := by
  let u₀ : Fin n → E := fun j ↦ ∑ s' : Fin t, b s' * algebraMap F E (v s' j)
  let loop := chainedCoveringLoop (E := E) C Γ (Module.finrank F C) le_rfl u₀
  have hdiff : u₀ - loop.1 = ∑ i, loop.2 i • embedWord (Γ i) :=
    chainedCoveringLoop_sub_eq_sum C Γ (Module.finrank F C) le_rfl u₀
  have hvec : chainedCoveringAlg C Γ b v s =
      ∑ i, b.repr (loop.2 i) s • Γ i := by
    ext j
    change b.repr ((u₀ - loop.1) j) s = (∑ i, b.repr (loop.2 i) s • Γ i) j
    rw [hdiff]
    simp only [Finset.sum_apply, Pi.smul_apply, embedWord, smul_eq_mul]
    calc
      b.repr (∑ i, loop.2 i * algebraMap F E (Γ i j)) s
          = b.coord s (∑ i, loop.2 i * algebraMap F E (Γ i j)) := rfl
      _ = ∑ i, b.coord s (loop.2 i * algebraMap F E (Γ i j)) := map_sum _ _ _
      _ = ∑ i, b.repr (loop.2 i) s * Γ i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsmul : loop.2 i * algebraMap F E (Γ i j) = Γ i j • loop.2 i := by
            rw [Algebra.smul_def, mul_comm]
          rw [hsmul, map_smul, smul_eq_mul, mul_comm, b.coord_apply]
  rw [hvec]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  have hgen := hΓ.1
  rw [LinearCode.isGeneratorMatrix_def] at hgen
  have hmem := Γ.row_mem_generatedBy i
  exact Eq.subst (motive := fun S : LinearCode F (Fin n) ↦ Γ.row i ∈ S) hgen hmem

/-- Equivalence between `Nat.ceil ((a : ℚ) / (b : ℚ))` and `(a + b - 1) / b` for `b > 0`. -/
private theorem nat_ceil_div_eq (a b : ℕ) (hb : 0 < b) :
    Nat.ceil ((a : ℚ) / (b : ℚ)) = (a + b - 1) / b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Nat.div_eq_of_lt (by omega : b - 1 < b)]
  · have hb_rat : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
    set m := (a + b - 1) / b
    have hpos : 1 ≤ m := Nat.div_pos (by omega) hb
    have hne_nat : m ≠ 0 := by omega
    have h1 : a + b - 1 < m * b + b := Nat.lt_div_mul_add (a := a + b - 1) hb
    have h2 : m * b ≤ a + b - 1 := Nat.div_mul_le_self (a + b - 1) b
    rw [Nat.ceil_eq_iff hne_nat]
    constructor
    · rw [Nat.cast_sub hpos, Nat.cast_one, sub_lt_iff_lt_add]
      refine lt_of_mul_lt_mul_right ?_ hb_rat.le
      rw [add_mul, one_mul, div_mul_cancel₀ _ hb_rat.ne']
      exact_mod_cast (by omega : m * b < a + b)
    · rw [div_le_iff₀ hb_rat]
      exact_mod_cast (by omega : a ≤ m * b)

/-- **Theorem 7, Part 2 (`chainedCoveringAlg_support_card_le`)**: There exists a coordinate subset
$I \subseteq \mathrm{Fin}\, n$ of cardinality $|I| \le \mu_t(C)$ such that
$\mathrm{supp}(v_s - \ell_s) \subseteq I$ for every $s \in \mathrm{Fin}\, t$, where
$\ell = \mathrm{chainedCoveringAlg}\, C\, \Gamma\, b\, v$. -/
theorem chainedCoveringAlg_support_card_le [Fintype F] {n t : ℕ} {C : LinearCode F (Fin n)}
    {Γ : Matrix (Fin (Module.finrank F C)) (Fin n) F} (hΓ : IsChainedGeneratorMatrix C Γ)
    (b : Module.Basis (Fin t) F E) (v : Fin t → Fin n → F) :
    ∃ I : Finset (Fin n), I.card ≤ ghwCoveringBound (Fintype.card F) t C ∧
      ∀ (s : Fin t) (j : Fin n), v s j - chainedCoveringAlg C Γ b v s j ≠ 0 → j ∈ I := by
  classical
  let k := Module.finrank F C
  let u₀ : Fin n → E := fun j ↦ ∑ s : Fin t, b s * algebraMap F E (v s j)
  let u_end : Fin n → E := (chainedCoveringLoop (E := E) C Γ k le_rfl u₀).1
  let I : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ u_end j ≠ 0
  have hcardE : Fintype.card E = Fintype.card F ^ t := by
    rw [Module.card_eq_pow_finrank (K := F) (V := E),
      Module.finrank_eq_card_basis b, Fintype.card_fin]
  refine ⟨I, ?_, ?_⟩
  · let I_lt := Finset.univ.filter fun j : Fin n ↦
      j.1 < generalizedHammingWeight C k ∧ u_end j ≠ 0
    let I_ge := Finset.univ.filter fun j : Fin n ↦
      generalizedHammingWeight C k ≤ j.1 ∧ u_end j ≠ 0
    have hdisj : Disjoint I_lt I_ge := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 := (Finset.mem_filter.mp hj1).2.1
      have h2 := (Finset.mem_filter.mp hj2).2.1
      omega
    have hunion : I = I_lt ∪ I_ge := by
      ext j
      simp only [I, I_lt, I_ge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_or_ge j.1 (generalizedHammingWeight C k) with hlt | hge
      · simp [hlt, not_le_of_gt hlt]
      · simp [hge, not_lt_of_ge hge]
    have hI_lt : I_lt.card ≤ generalizedHammingWeight C k -
        ∑ r ∈ Finset.range k,
          (generalizedHammingWeight C (r + 1) - generalizedHammingWeight C r +
            Fintype.card E - 1) / Fintype.card E :=
      chainedCoveringLoop_weight_prefix_le hΓ k le_rfl u₀
    have hdk_le_n : generalizedHammingWeight C k ≤ n := by
      simpa using generalizedHammingWeight_le_card C (le_refl k)
    have hI_ge : I_ge.card ≤ n - generalizedHammingWeight C k := by
      have hsub : I_ge ⊆ Finset.univ.filter fun j : Fin n ↦ generalizedHammingWeight C k ≤ j.1 :=
        fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
      refine (Finset.card_le_card hsub).trans ?_
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (fun j : Fin n ↦ generalizedHammingWeight C k ≤ j.1)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      have hlt_card :
          (Finset.univ.filter fun j : Fin n ↦ ¬ generalizedHammingWeight C k ≤ j.1).card =
            generalizedHammingWeight C k := by
        have heq : (Finset.univ.filter fun j : Fin n ↦ ¬ generalizedHammingWeight C k ≤ j.1) =
            (Finset.range (generalizedHammingWeight C k)).attach.map
              ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hdk_le_n⟩,
               fun x y hxy ↦ Subtype.ext (Fin.mk.inj hxy)⟩ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Finset.mem_map,
            Finset.mem_attach]
          exact ⟨fun hj ↦ ⟨⟨j.1, Finset.mem_range.mpr hj⟩, rfl⟩,
            fun ⟨⟨m, hm⟩, hmj⟩ ↦ hmj ▸ Finset.mem_range.mp hm⟩
        rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
      omega
    have hsum_prev_le : ∑ r ∈ Finset.range k,
        (generalizedHammingWeight C (r + 1) - generalizedHammingWeight C r +
          Fintype.card E - 1) / Fintype.card E ≤ generalizedHammingWeight C k := by
      calc
        ∑ r ∈ Finset.range k,
            (generalizedHammingWeight C (r + 1) - generalizedHammingWeight C r +
              Fintype.card E - 1) / Fintype.card E
          ≤ ∑ r ∈ Finset.range k,
              (generalizedHammingWeight C (r + 1) - generalizedHammingWeight C r) :=
            Finset.sum_le_sum fun r _ ↦ ceil_div_le_self _ Fintype.card_pos
        _ = generalizedHammingWeight C k := sum_ghw_diff_eq C (le_refl k)
    have hsum_eq : ∑ r ∈ Finset.Icc 1 k,
        Nat.ceil (((generalizedHammingWeight C r - generalizedHammingWeight C (r - 1) : ℕ) : ℚ) /
          ((Fintype.card F ^ t : ℕ) : ℚ)) =
        ∑ r ∈ Finset.range k,
          (generalizedHammingWeight C (r + 1) - generalizedHammingWeight C r +
            Fintype.card E - 1) / Fintype.card E := by
      rw [← hcardE]
      have hbij : Finset.Icc 1 k = (Finset.range k).map ⟨(· + 1), add_left_injective 1⟩ := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r - 1, by omega, by omega⟩,
          fun ⟨m, hm, hmr⟩ ↦ ⟨by omega, by omega⟩⟩
      rw [hbij, Finset.sum_map]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [Function.Embedding.coeFn_mk]
      rw [Nat.add_sub_cancel, nat_ceil_div_eq _ _ Fintype.card_pos]
    rw [hunion, Finset.card_union_of_disjoint hdisj, ghwCoveringBound_def, Fintype.card_fin]
    change I_lt.card + I_ge.card ≤
      n - ∑ r ∈ Finset.Icc 1 k,
        Nat.ceil (((generalizedHammingWeight C r - generalizedHammingWeight C (r - 1) : ℕ) : ℚ) /
          ((Fintype.card F ^ t : ℕ) : ℚ))
    rw [hsum_eq]
    omega
  · intro s j hne
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ j, fun hu0 ↦ hne ?_⟩
    have hsum_l : ∑ s' : Fin t, b s' * algebraMap F E (chainedCoveringAlg C Γ b v s' j) =
        u₀ j - u_end j := by
      have hrepr := b.sum_repr (u₀ j - u_end j)
      rw [← hrepr]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      change b s' * algebraMap F E (b.repr (u₀ j - u_end j) s') =
        b.repr (u₀ j - u_end j) s' • b s'
      rw [Algebra.smul_def, mul_comm]
    have hu_end_eq : u_end j =
        ∑ s' : Fin t, (v s' j - chainedCoveringAlg C Γ b v s' j) • b s' := by
      calc
        u_end j = u₀ j - (u₀ j - u_end j) := by ring
        _ = (∑ s' : Fin t, b s' * algebraMap F E (v s' j)) -
            (∑ s' : Fin t, b s' * algebraMap F E (chainedCoveringAlg C Γ b v s' j)) := by
              rw [hsum_l]
        _ = ∑ s' : Fin t,
              (algebraMap F E (v s' j - chainedCoveringAlg C Γ b v s' j)) * b s' := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              rw [map_sub, mul_comm (b s'), mul_comm (b s'), sub_mul]
        _ = ∑ s' : Fin t, (v s' j - chainedCoveringAlg C Γ b v s' j) • b s' := by
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              rw [Algebra.smul_def]
    rw [hu_end_eq] at hu0
    exact Fintype.linearIndependent_iff.mp b.linearIndependent _ hu0 s

end Algorithm1

/-! ### Source Erratum Counterexample over $\mathbb{F}_3$ -/

section SignErratumCounterexample

/-- The unedited output expression from Line 11 of Algorithm 1 in `arXiv:2305.05157v1`, which
decomposes $u_{\mathrm{end}} - u_0 = \sum_{s=1}^t b_s \ell_s$ instead of
$u_0 - u_{\mathrm{end}} = \sum_{s=1}^t b_s \ell_s$. -/
noncomputable def paperSignBugAlg {F E : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] {n t : ℕ} (C : LinearCode F (Fin n))
    (Γ : Matrix (Fin (Module.finrank F C)) (Fin n) F)
    (b : Module.Basis (Fin t) F E) (v : Fin t → Fin n → F) : Fin t → Fin n → F :=
  let u₀ : Fin n → E := fun j ↦ ∑ s : Fin t, b s * algebraMap F E (v s j)
  let u_end : Fin n → E :=
    (chainedCoveringLoop (E := E) C Γ (Module.finrank F C) le_rfl u₀).1
  fun s j ↦ b.repr (u_end j - u₀ j) s

/-- **Counterexample to the unedited sign in Algorithm 1 over $\mathbb{F}_3$**: for $n = k = t = 1$,
$C = \top \le (\mathrm{Fin}\, 1 \to \mathrm{ZMod}\, 3)$, $\Gamma = [1]$, and $v_0 = (1)$,
$\Gamma$ is a chained generator matrix of $C$ and $\mu_1(C) = 0$, yet `paperSignBugAlg` outputs
$\ell_0 = (2)$ with $\mathrm{supp}(v_0 - \ell_0) = \{0\}$ of size $1 > 0 = \mu_1(C)$, whereas the
repaired `chainedCoveringAlg` outputs $\ell_0 = (1)$ with support size $0 \le \mu_1(C)$. -/
theorem paperSignBugAlg_not_covering_f3 :
    let C : LinearCode (ZMod 3) (Fin 1) := ⊤
    let Γ : Matrix (Fin (Module.finrank (ZMod 3) C)) (Fin 1) (ZMod 3) := fun _ _ ↦ 1
    let b : Module.Basis (Fin 1) (ZMod 3) (ZMod 3) := Module.Basis.singleton (Fin 1) (ZMod 3)
    let v : Fin 1 → Fin 1 → ZMod 3 := fun _ _ ↦ 1
    IsChainedGeneratorMatrix C Γ ∧
      ghwCoveringBound (Fintype.card (ZMod 3)) 1 C = 0 ∧
      (Finset.univ.filter fun j : Fin 1 ↦ v 0 j - paperSignBugAlg C Γ b v 0 j ≠ 0).card = 1 ∧
      (Finset.univ.filter fun j : Fin 1 ↦ v 0 j - chainedCoveringAlg C Γ b v 0 j ≠ 0).card = 0 := by
  intro C Γ b v
  have hdim : Module.finrank (ZMod 3) C = 1 := by
    change Module.finrank (ZMod 3) ↥(⊤ : Submodule (ZMod 3) (Fin 1 → ZMod 3)) = 1
    rw [finrank_top, Module.finrank_fin_fun]
  have hd1 : generalizedHammingWeight C 1 = 1 := by
    have hle : generalizedHammingWeight C 1 ≤ 1 := by
      simpa using generalizedHammingWeight_le_card C (by rw [hdim])
    have hpos : 0 < generalizedHammingWeight C 1 := by
      simpa using ghw_lt_succ C (m := 0) (by rw [hdim])
    omega
  let idx0 : Fin (Module.finrank (ZMod 3) C) := ⟨0, by rw [hdim]; exact Nat.zero_lt_one⟩
  have hΓ_gen : C.IsGeneratorMatrix Γ := by
    rw [LinearCode.isGeneratorMatrix_def]
    refine le_antisymm le_top ?_
    intro x _
    have hx : x = x 0 • Γ.row idx0 := by
      ext j; fin_cases j
      change x 0 = x 0 * Γ idx0 0
      simp [Γ]
    rw [hx]
    exact Submodule.smul_mem _ _ (Γ.row_mem_generatedBy idx0)
  have hΓ_li : LinearIndependent (ZMod 3) Γ.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi : i = idx0 := Fin.ext (by omega)
    subst hi
    have h0 := congrFun hg 0
    have huniv : (Finset.univ : Finset (Fin (Module.finrank (ZMod 3) C))) = {idx0} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by omega)
    rw [Finset.sum_apply, huniv, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul] at h0
    change g idx0 * Γ idx0 0 = 0 at h0
    simpa [Γ] using h0
  have hΓ_chain : IsChainedGeneratorMatrix C Γ := by
    refine ⟨hΓ_gen, hΓ_li, ?_, ?_⟩
    · intro r
      have hr0 : r.1 = 0 := by omega
      rw [hr0, zero_add, hd1]
      have hsupp : (⋃ i ≤ r, Function.support (Γ.row i)) = Set.univ := by
        ext j; fin_cases j
        simp only [Set.mem_iUnion, Function.mem_support, Set.mem_univ, iff_true]
        refine ⟨r, le_rfl, ?_⟩
        change Γ r 0 ≠ 0
        simp [Γ]
      rw [hsupp, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    · intro r j hij
      have hr0 : r.1 = 0 := by omega
      rw [hr0, zero_add, hd1] at hij
      omega
  have hbound : ghwCoveringBound (Fintype.card (ZMod 3)) 1 C = 0 := by
    rw [ghwCoveringBound_def, Fintype.card_fin, hdim, ZMod.card 3]
    have hicc : Finset.Icc 1 1 = {1} := rfl
    rw [hicc, Finset.sum_singleton, Nat.sub_self, generalizedHammingWeight_zero, hd1]
    norm_num
  have hbest : bestScalar (E := ZMod 3) (ghwInterval C idx0) (fun _ ↦ 1) (Γ idx0) = 1 := by
    have hInt : ghwInterval C idx0 = {0} := by
      ext j; fin_cases j
      simp [ghwInterval, idx0, generalizedHammingWeight_zero, hd1]
    have hle := agreementCount_le_bestScalar (E := ZMod 3) (ghwInterval C idx0)
      (fun _ ↦ 1) (Γ idx0) 1
    let a := bestScalar (E := ZMod 3) (ghwInterval C idx0) (fun _ ↦ 1) (Γ idx0)
    change a = 1
    have hag1 : agreementCount (ghwInterval C idx0) (fun _ ↦ (1 : ZMod 3)) (Γ idx0) 1 = 1 := by
      unfold agreementCount
      rw [hInt, Finset.filter_singleton]
      simp [Γ]
    have haga : agreementCount (ghwInterval C idx0) (fun _ ↦ (1 : ZMod 3)) (Γ idx0) a =
        if (1 : ZMod 3) - a = 0 then 1 else 0 := by
      unfold agreementCount
      rw [hInt, Finset.filter_singleton]
      simp only [Γ, map_one, mul_one]
      split_ifs with h <;> simp
    rw [hag1, haga] at hle
    split_ifs at hle with hsub
    · exact (sub_eq_zero.mp hsub).symm
    · omega
  have hloop1 : ∀ (m : ℕ) (hm : m ≤ Module.finrank (ZMod 3) C), m = 1 →
      (chainedCoveringLoop (E := ZMod 3) C Γ m hm (fun _ ↦ 1)).1 0 = 0 := by
    rintro m hm rfl
    simp [chainedCoveringLoop, idx0, hbest, embedWord, Γ]
  have hu_end : (chainedCoveringLoop (E := ZMod 3) C Γ (Module.finrank (ZMod 3) C) le_rfl
      (fun j ↦ ∑ s : Fin 1, b s * algebraMap (ZMod 3) (ZMod 3) (v s j))).1 0 = 0 := by
    have hu0 : (fun j : Fin 1 ↦ ∑ s : Fin 1, b s * algebraMap (ZMod 3) (ZMod 3) (v s j)) =
        fun _ ↦ 1 := by
      ext j; fin_cases j; simp [b, v]
    rw [hu0]
    exact hloop1 (Module.finrank (ZMod 3) C) le_rfl hdim
  have hbug_val : paperSignBugAlg C Γ b v 0 0 = 2 := by
    change b.repr ((chainedCoveringLoop (E := ZMod 3) C Γ _ le_rfl _).1 0 - _) 0 = 2
    rw [hu_end]
    suffices -(1 : ZMod 3) = 2 by simpa [b, v] using this
    decide
  have hrep_val : chainedCoveringAlg C Γ b v 0 0 = 1 := by
    change b.repr (_ - (chainedCoveringLoop (E := ZMod 3) C Γ _ le_rfl _).1 0) 0 = 1
    rw [hu_end]
    simp [b, v]
  refine ⟨hΓ_chain, hbound, ?_, ?_⟩
  · have hf : (Finset.univ.filter fun j : Fin 1 ↦ v 0 j - paperSignBugAlg C Γ b v 0 j ≠ 0) =
        Finset.univ := by
      ext j; fin_cases j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      change v 0 0 - paperSignBugAlg C Γ b v 0 0 ≠ 0
      rw [hbug_val]
      decide
    rw [hf, Finset.card_univ, Fintype.card_fin]
  · have hf : (Finset.univ.filter fun j : Fin 1 ↦ v 0 j - chainedCoveringAlg C Γ b v 0 j ≠ 0) =
        ∅ := by
      ext j; fin_cases j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not]
      change v 0 0 - chainedCoveringAlg C Γ b v 0 0 = 0
      rw [hrep_val]
      simp [v]
    rw [hf, Finset.card_empty]

end SignErratumCounterexample

/-! ### Section 3.3: Complexity Analysis of Algorithm 1 (Theorem 8) -/

section ComplexityAnalysis

/-- Bit-level arithmetic cost model of Algorithm 1 (Section 3.3, Theorem 8) for an $[n, k]_q$
chained code with GHWs $d_0 = 0, d_1, \ldots, d_k$ and parameter $t$:
* Initialization $u_0 = \sum_{s=1}^t b_s v_s$: $n \cdot t \cdot B^2$ bit operations, where
  $B = \log_2 q + 1$ bounds the bit-length of an $\mathbb{F}_q$ element;
* In iteration $i \in \{0, \ldots, k-1\}$: computing $(d_{i+1} - d_i)$ inverses $r_{i,j}^{-1}$ in
  $\mathbb{F}_q$ ($B^2$ each) and products $u_j r_{i,j}^{-1}$ ($t B^2$ each), plus updating
  $u \gets u - a_i r_i$ across $n$ coordinates ($n (t B^2 + t B)$ bit operations);
* Final basis decomposition $u_0 - u = \sum_{s=1}^t b_s \ell_s$: $n \cdot t \cdot B$ operations. -/
noncomputable def chainedCoveringAlgSteps {F : Type*} [Field F] {n : ℕ} (q t k : ℕ)
    (C : LinearCode F (Fin n)) : ℕ :=
  let B := Nat.log 2 q + 1
  n * t * B ^ 2 +
    (∑ i ∈ Finset.range k,
      ((generalizedHammingWeight C (i + 1) - generalizedHammingWeight C i) * (B ^ 2 + t * B ^ 2) +
        n * (t * B ^ 2 + t * B))) +
    n * t * B

/-- **Theorem 8 (`chainedCoveringAlgSteps_le`)**: For any $[n, k]_q$ chained code $C$ with
$k \ge 1$ and $t \ge 1$, the bit-operation count `chainedCoveringAlgSteps q t k C` is
$O(n t k (\log_2 q + 1)^2)$, bounded explicitly by
$6 \cdot n \cdot t \cdot k \cdot (\log_2 q + 1)^2$. -/
theorem chainedCoveringAlgSteps_le {F : Type*} [Field F] {n : ℕ} {C : LinearCode F (Fin n)}
    (q : ℕ) {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) (hdim : Module.finrank F C = k) :
    chainedCoveringAlgSteps q t k C ≤ 6 * n * t * k * (Nat.log 2 q + 1) ^ 2 := by
  let B := Nat.log 2 q + 1
  have hB_pos : 1 ≤ B := Nat.succ_pos _
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have htel : ∑ i ∈ Finset.range k,
      (generalizedHammingWeight C (i + 1) - generalizedHammingWeight C i) =
      generalizedHammingWeight C k :=
    sum_ghw_diff_eq C (by omega)
  have hdk_le_n : generalizedHammingWeight C k ≤ n := by
    simpa using generalizedHammingWeight_le_card C (by omega : k ≤ Module.finrank F C)
  unfold chainedCoveringAlgSteps
  dsimp only
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, htel, Finset.sum_const, Finset.card_range,
    smul_eq_mul]
  have h1 : generalizedHammingWeight C k * (B ^ 2 + t * B ^ 2) ≤ 2 * n * t * k * B ^ 2 := by
    calc
      generalizedHammingWeight C k * (B ^ 2 + t * B ^ 2)
          ≤ n * (2 * t * B ^ 2) := by
            refine Nat.mul_le_mul hdk_le_n ?_
            have : 1 * B ^ 2 ≤ t * B ^ 2 := Nat.mul_le_mul_right _ ht
            nlinarith
      _ = 2 * n * t * 1 * B ^ 2 := by ring
      _ ≤ 2 * n * t * k * B ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)
  have h3 : k * (n * (t * B ^ 2 + t * B)) ≤ 2 * n * t * k * B ^ 2 := by
    calc
      k * (n * (t * B ^ 2 + t * B))
          ≤ k * (n * (t * B ^ 2 + t * B ^ 2)) :=
            Nat.mul_le_mul_left k (Nat.mul_le_mul_left n
              (Nat.add_le_add_left (Nat.mul_le_mul_left t hB2) _))
      _ = 2 * n * t * k * B ^ 2 := by ring
  have h4 : n * t * B ^ 2 ≤ n * t * k * B ^ 2 := by
    calc
      n * t * B ^ 2 = n * t * 1 * B ^ 2 := by ring
      _ ≤ n * t * k * B ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)
  have h5 : n * t * B ≤ n * t * k * B ^ 2 :=
    (Nat.mul_le_mul_left (n * t) hB2).trans h4
  calc
    n * t * B ^ 2 +
        (generalizedHammingWeight C k * (B ^ 2 + t * B ^ 2) + k * (n * (t * B ^ 2 + t * B))) +
        n * t * B
      ≤ n * t * k * B ^ 2 + (2 * n * t * k * B ^ 2 + 2 * n * t * k * B ^ 2) +
          n * t * k * B ^ 2 :=
        Nat.add_le_add (Nat.add_le_add h4 (Nat.add_le_add h1 h3)) h5
    _ = 6 * n * t * k * B ^ 2 := by ring

end ComplexityAnalysis

/-! ### Appendix A: Concrete Worked Example on $\mathrm{RM}_2(1, 3)$ -/

section AppendixAWorkedExample

/-- The explicit $4 \times 8$ chained generator matrix $\Gamma(C)$ of $\mathrm{RM}_2(1, 3)$ from
Appendix A of `arXiv:2305.05157v1`:
$$g_1 = (1,1,1,1,0,0,0,0),\quad g_2 = (1,1,0,0,1,1,0,0),$$
$$g_3 = (1,0,1,0,1,0,1,0),\quad g_4 = (1,1,1,1,1,1,1,1).$$ -/
def rm13ChainedMatrix : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  !![1, 1, 1, 1, 0, 0, 0, 0;
     1, 1, 0, 0, 1, 1, 0, 0;
     1, 0, 1, 0, 1, 0, 1, 0;
     1, 1, 1, 1, 1, 1, 1, 1]

/-- The target vector $v_0 = (1, 0, 0, 1, 1, 1, 0, 1) \in \mathbb{F}_2^8$ from Appendix A. -/
def appendixATargetVec : Fin 8 → ZMod 2 :=
  ![1, 0, 0, 1, 1, 1, 0, 1]

/-- First Appendix A covering codeword $(1, 0, 0, 1, 1, 0, 0, 1) = g_4 - g_3 - g_2$, at Hamming
distance $1 \le 3$ from `appendixATargetVec`. -/
def appendixACodeword1 : Fin 8 → ZMod 2 :=
  ![1, 0, 0, 1, 1, 0, 0, 1]

/-- Second Appendix A covering codeword $(1, 0, 1, 0, 0, 1, 0, 1) = g_4 - g_3 - g_1$, at Hamming
distance $3 \le 3$ from `appendixATargetVec`. -/
def appendixACodeword2 : Fin 8 → ZMod 2 :=
  ![1, 0, 1, 0, 0, 1, 0, 1]

/-- Verification of all step-by-step equations in Appendix A of `arXiv:2305.05157v1`:
* After subtracting $g_4$ and $g_3$, the residual vector is $(1, 1, 0, 0, 1, 0, 0, 0)$
  (noting the typo in the second bullet of Appendix A line 807 where $v - 0 \cdot g_2$ was copied
  as $(0,0,0,0,0,1,0,0)$ instead of $(1,1,0,0,1,0,0,0)$, as confirmed by the subsequent step
  $(v_1,\ldots,v_4) = (1,1,0,0)$ on line 809);
* Branch 1 ($a_2 = 1, a_1 = 0$) leaves residual $(0,0,0,0,0,1,0,0)$ of weight $1 \le 3$ and
  produces codeword `appendixACodeword1` $\in \mathrm{rowSpan}(\Gamma)$;
* Branch 2 ($a_2 = 0, a_1 = 1$) leaves residual $(0,0,1,1,1,0,0,0)$ of weight $3 \le 3$ and
  produces codeword `appendixACodeword2` $\in \mathrm{rowSpan}(\Gamma)$;
* The prefixes of rows $1, 2, 3, 4$ of `rm13ChainedMatrix` have support sizes $(4, 6, 7, 8)$,
  giving the covering bound $8 - (\lceil 4/2 \rceil + \lceil 2/2 \rceil + \lceil 1/2 \rceil +
  \lceil 1/2 \rceil) = 3$. -/
theorem appendixA_worked_example_verified :
    let C := rm13ChainedMatrix.generatedBy
    appendixACodeword1 ∈ C ∧
      appendixACodeword2 ∈ C ∧
      hammingDist appendixATargetVec appendixACodeword1 = 1 ∧
      hammingDist appendixATargetVec appendixACodeword2 = 3 ∧
      (∀ r : Fin 4,
        ((Finset.univ.filter fun i : Fin 4 ↦ i ≤ r).biUnion
          (fun i ↦ Finset.univ.filter fun j : Fin 8 ↦ rm13ChainedMatrix i j ≠ 0)).card =
          ![4, 6, 7, 8] r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : appendixACodeword1 =
        rm13ChainedMatrix.row 3 - rm13ChainedMatrix.row 2 - rm13ChainedMatrix.row 1 := by
      ext j; fin_cases j <;> decide
    rw [h1]
    exact Submodule.sub_mem _
      (Submodule.sub_mem _ (rm13ChainedMatrix.row_mem_generatedBy 3)
        (rm13ChainedMatrix.row_mem_generatedBy 2))
      (rm13ChainedMatrix.row_mem_generatedBy 1)
  · have h2 : appendixACodeword2 =
        rm13ChainedMatrix.row 3 - rm13ChainedMatrix.row 2 - rm13ChainedMatrix.row 0 := by
      ext j; fin_cases j <;> decide
    rw [h2]
    exact Submodule.sub_mem _
      (Submodule.sub_mem _ (rm13ChainedMatrix.row_mem_generatedBy 3)
        (rm13ChainedMatrix.row_mem_generatedBy 2))
      (rm13ChainedMatrix.row_mem_generatedBy 0)
  · decide
  · decide
  · intro r
    fin_cases r <;> decide

end AppendixAWorkedExample

end Papers.arxiv_2305_05157
