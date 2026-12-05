module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico Cantone, Simone Faro, Arianna
   Pavone, Caterina Viola, "Longest Common Substring and Longest Palindromic Substring in
   $\tilde{\mathcal{O}}(\sqrt{n})$ Time", arXiv:2309.01250, https://arxiv.org/abs/2309.01250.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01250.Strings
public import Papers.arxiv_2309_01250.MuxAndRunStats
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Controlled Circular Shift (`ROT`) and Fixed Prefix Matching (`FPM`) Circuits

This module constructs explicit elementary-gate quantum circuits over `{H, X, Z, CNOT, Toffoli}`
(`LayeredCircuit`) for two of the three core operators in `arXiv:2309.01250`, Section 4 (Table 2):

- `rotCircuit` (`ROT`, `main.tex:346-360`): controlled circular rightward shift of a length-`2^p`
  string over `w`-bit characters (`Fin w → Bool`) by a `p`-qubit shift register `|j⟩`, decomposed
  into `p` binary stages where each controlled shift by `2^b` factors into two parallel Fredkin
  involution layers `R_0` (`k ↦ (-k) mod n`) and `R_{2^b}` (`k ↦ (2^b - k) mod n`) fed by a
  log-depth CNOT fanout tree. Depth `≤ p * (2 ⌈log₂(2^p * w + 1)⌉ + 6) = O(log² n + log n log w)`,
  with `rotCircuit.inv` implementing the leftward rotation `rotLeft`.
- `fpmCircuit` (`FPM`, `main.tex:396-404`): read-only fixed-prefix matching checking
  `phiPred x y 0 0 d` for a `(p+1)`-bit length `d ≤ 2^p`, using parallel `d`-fanout, parallel
  `eqBitsCircuit` and `ltConstCircuit` per character index, a balanced `andTree`, and Bennett
  uncomputation. Depth `≤ 10 * p + 2 ⌈log₂ w⌉ + 23 = O(log n + log w)`.
-/

namespace Papers.arxiv_2309_01250

open Cslib.Quantum

public section

/-! ### String Register Decoding and Column Embeddings -/

/-- Read a length-`n` string of `w`-bit characters from a flat qubit assignment `x` via
`str : Fin (n * w) ↪ Fin m`. -/
@[expose] def readStr {m n w : ℕ} (x : Fin m → Bool) (str : Fin (n * w) ↪ Fin m) :
    Fin n → (Fin w → Bool) :=
  fun k c ↦ x (embRow str k c)

/-- Pointwise evaluation of `readStr x str` at character `k` and bit `c`. -/
theorem readStr_apply {m n w : ℕ} (x : Fin m → Bool) (str : Fin (n * w) ↪ Fin m)
    (k : Fin n) (c : Fin w) : readStr x str k c = x (embRow str k c) := rfl

/-- Column `j` of a flattened `A × B` wire pool `e : Fin (A * B) ↪ Fin m`. -/
@[expose] def embCol {A B m : ℕ} (e : Fin (A * B) ↪ Fin m) (j : Fin B) : Fin A ↪ Fin m where
  toFun i := embRow e i j
  inj' a b heq := by
    by_contra hne
    exact Finset.disjoint_left.mp (disjoint_embRow e hne)
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩)

@[simp] theorem embCol_apply {A B m : ℕ} (e : Fin (A * B) ↪ Fin m) (j : Fin B) (i : Fin A) :
    embCol e j i = embRow e i j := rfl

theorem image_embCol_subset {A B m : ℕ} (e : Fin (A * B) ↪ Fin m) (j : Fin B) :
    Finset.univ.image (embCol e j) ⊆ Finset.univ.image e := by
  intro w hw
  rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
  exact image_embRow_subset e i (Finset.mem_image_of_mem _ (Finset.mem_univ j))

theorem disjoint_embCol {A B m : ℕ} (e : Fin (A * B) ↪ Fin m) {j₁ j₂ : Fin B} (hne : j₁ ≠ j₂) :
    Disjoint (Finset.univ.image (embCol e j₁)) (Finset.univ.image (embCol e j₂)) := by
  refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
  rcases Finset.mem_image.mp hw₁ with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hw₂ with ⟨b, _, hb⟩
  by_cases hab : a = b
  · subst hab
    exact hne ((embRow e a).injective hb.symm)
  · exact Finset.disjoint_left.mp (disjoint_embRow e hab)
      (Finset.mem_image_of_mem _ (Finset.mem_univ j₁))
      (Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, hb⟩)

/-- Every wire in `Finset.univ.image e` for `e : Fin (A * B) ↪ Fin m` belongs to `embRow e k c`
for a unique `(k, c)`. -/
theorem mem_image_mul_iff {A B m : ℕ} (e : Fin (A * B) ↪ Fin m) (w : Fin m) :
    w ∈ Finset.univ.image e ↔ ∃ (k : Fin A) (c : Fin B), embRow e k c = w := by
  constructor
  · intro hw
    rcases Finset.mem_image.mp hw with ⟨idx, _, rfl⟩
    have hB : 0 < B := by
      by_contra h0
      have hB0 : B = 0 := by omega
      have := idx.isLt
      simp [hB0] at this
    refine ⟨⟨idx.val / B, Nat.div_lt_of_lt_mul (mul_comm A B ▸ idx.isLt)⟩,
      ⟨idx.val % B, Nat.mod_lt _ hB⟩, ?_⟩
    change e ⟨idx.val / B * B + idx.val % B, _⟩ = e idx
    congr 1
    exact Fin.ext (by dsimp; rw [mul_comm]; exact Nat.div_add_mod idx.val B)
  · rintro ⟨k, c, rfl⟩
    exact image_embRow_subset e k (Finset.mem_image_of_mem _ (Finset.mem_univ c))

/-- Computational basis states `ket x` are injective in the bit assignment `x`. -/
theorem ket_injective {m : ℕ} {x y : Fin m → Bool} (h : ket x = ket y) : x = y := by
  by_contra hne
  have h0 := congrArg (fun v : Qubits m ↦ v.ofLp x) h
  simp [ket_apply, hne] at h0

/-! ### Involution Decomposition of Cyclic Shifts -/

/-- Reflection involution `k ↦ (-k) mod n` on `Fin n`. -/
@[expose] def invZero (n : ℕ) (hn : 0 < n) (k : Fin n) : Fin n :=
  ⟨(n - k.val) % n, Nat.mod_lt _ hn⟩

/-- Reflection involution `k ↦ (s - k) mod n` on `Fin n`. -/
@[expose] def invShift (n : ℕ) (hn : 0 < n) (s : ℕ) (k : Fin n) : Fin n :=
  ⟨(s % n + n - k.val) % n, Nat.mod_lt _ hn⟩

theorem invZero_invZero (n : ℕ) (hn : 0 < n) (k : Fin n) :
    invZero n hn (invZero n hn k) = k := by
  apply Fin.ext
  dsimp only [invZero]
  have hk := k.isLt
  by_cases h0 : k.val = 0
  · simp [h0]
  · have h1 : (n - k.val) % n = n - k.val := Nat.mod_eq_of_lt (by omega)
    rw [h1, show n - (n - k.val) = k.val by omega, Nat.mod_eq_of_lt hk]

theorem invShift_invShift (n : ℕ) (hn : 0 < n) (s : ℕ) (k : Fin n) :
    invShift n hn s (invShift n hn s k) = k := by
  apply Fin.ext
  dsimp only [invShift]
  set r := s % n
  have hr : r < n := Nat.mod_lt s hn
  have hk := k.isLt
  by_cases hkr : k.val ≤ r
  · have h1 : (r + n - k.val) % n = r - k.val := by
      rw [show r + n - k.val = n + (r - k.val) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [h1, show r + n - (r - k.val) = n + k.val by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt hk]
  · have h1 : (r + n - k.val) % n = r + n - k.val := Nat.mod_eq_of_lt (by omega)
    rw [h1, show r + n - (r + n - k.val) = k.val by omega, Nat.mod_eq_of_lt hk]

/-- Composing `invZero` after `invShift s` equals `(k - s) mod n`, matching `rotRight`. -/
theorem invZero_invShift (n : ℕ) (hn : 0 < n) (s : ℕ) (k : Fin n) :
    invZero n hn (invShift n hn s k) =
      ⟨(k.val + (n - s % n)) % n, Nat.mod_lt _ hn⟩ := by
  apply Fin.ext
  dsimp only [invZero, invShift]
  set r := s % n
  have hr : r < n := Nat.mod_lt s hn
  have hk := k.isLt
  by_cases hkr : k.val ≤ r
  · have h1 : (r + n - k.val) % n = r - k.val := by
      rw [show r + n - k.val = n + (r - k.val) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    by_cases heq : k.val = r
    · simp [heq, show r + (n - r) = n by omega]
    · rw [Nat.mod_eq_of_lt (by omega), show k.val + (n - r) = n - (r - k.val) by omega,
        Nat.mod_eq_of_lt (by omega)]
  · have h1 : (r + n - k.val) % n = r + n - k.val := Nat.mod_eq_of_lt (by omega)
    rw [h1, show n - (r + n - k.val) = k.val - r by omega, Nat.mod_eq_of_lt (by omega),
      show k.val + (n - r) = n + (k.val - r) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]

/-! ### Parallel Controlled Involution Layer (`depth ≤ 3`) -/

/-- Canonical swap pairs `(k, c)` with `k < f k` for an involution `f : Fin n → Fin n`. -/
private def involPairs (n w : ℕ) (f : Fin n → Fin n) : List (Fin n × Fin w) :=
  ((List.finRange n).filter fun k ↦ decide (k.val < (f k).val)).flatMap fun k ↦
    (List.finRange w).map fun c ↦ (k, c)

private theorem mem_involPairs {n w : ℕ} {f : Fin n → Fin n} {p : Fin n × Fin w} :
    p ∈ involPairs n w f ↔ p.1.val < (f p.1).val := by
  simp only [involPairs, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨k, hk, c, hEq⟩
    cases hEq; exact hk
  · intro hk
    exact ⟨p.1, hk, p.2, rfl⟩

private theorem nodup_involPairs (n w : ℕ) (f : Fin n → Fin n) :
    (involPairs n w f).Nodup := by
  unfold involPairs
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro k _
    exact (List.nodup_finRange w).map fun a b h ↦ by injection h
  · refine ((List.nodup_finRange n).filter _).imp_of_mem fun {k₁ k₂} _ _ hne p hp₁ hp₂ ↦ ?_
    rcases List.mem_map.mp hp₁ with ⟨c₁, _, rfl⟩
    rcases List.mem_map.mp hp₂ with ⟨c₂, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

/-- Parallel layer of Fredkin gates swapping `embRow str k c` with `embRow str (f k) c`
controlled on `embRow ctrl k c`, for every pair `k < f k` (`depth ≤ 3`). -/
private noncomputable def ctrlInvolLayer {m n w : ℕ} (f : Fin n → Fin n)
    (hf : ∀ k, f (f k) = k) (ctrl str : Fin (n * w) ↪ Fin m)
    (hcs : Disjoint (Finset.univ.image ctrl) (Finset.univ.image str)) : LayeredCircuit m :=
  let pairs := involPairs n w f
  let gates : List (LayeredCircuit m) := pairs.attach.map fun ⟨p, hp⟩ ↦
    have hlt : p.1.val < (f p.1).val := mem_involPairs.mp hp
    have hne : p.1 ≠ f p.1 := fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h)
    fredkinGate (embRow ctrl p.1 p.2) (embRow str p.1 p.2) (embRow str (f p.1) p.2)
      (ne_of_disjoint_image (Disjoint.mono (image_embRow_subset ctrl p.1)
        (image_embRow_subset str p.1) hcs) p.2 p.2)
      (ne_of_disjoint_image (Disjoint.mono (image_embRow_subset ctrl p.1)
        (image_embRow_subset str (f p.1)) hcs) p.2 p.2)
      (ne_of_disjoint_image (disjoint_embRow str hne) p.2 p.2)
  have hdisj : gates.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.wireSet c₂.wireSet) := by
    rw [List.pairwise_map]
    have hnd : pairs.attach.Nodup := (nodup_involPairs n w f).attach
    refine hnd.imp_of_mem fun {a b} _ _ hne_sub ↦ ?_
    rcases a with ⟨⟨k₁, c₁⟩, hp₁⟩
    rcases b with ⟨⟨k₂, c₂⟩, hp₂⟩
    have hne : (k₁, c₁) ≠ (k₂, c₂) := fun h ↦ hne_sub (Subtype.ext h)
    have hlt₁ : k₁.val < (f k₁).val := mem_involPairs.mp hp₁
    have hlt₂ : k₂.val < (f k₂).val := mem_involPairs.mp hp₂
    simp only [wireSet_fredkinGate]
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
    have hne_pair : ∀ (a₁ a₂ : Fin n) (b₁ b₂ : Fin w), (a₁ ≠ a₂ ∨ b₁ ≠ b₂) →
        embRow str a₁ b₁ ≠ embRow str a₂ b₂ := fun a₁ a₂ b₁ b₂ h hab ↦ by
      rcases h with ha | hb
      · exact ne_of_disjoint_image (disjoint_embRow str ha) b₁ b₂ hab
      · by_cases ha : a₁ = a₂
        · subst ha; exact hb ((embRow str a₁).injective hab)
        · exact ne_of_disjoint_image (disjoint_embRow str ha) b₁ b₂ hab
    have hne_ctrl : embRow ctrl k₁ c₁ ≠ embRow ctrl k₂ c₂ := fun hab ↦ by
      by_cases hk : k₁ = k₂
      · subst hk; exact hne (by rw [(embRow ctrl k₁).injective hab])
      · exact ne_of_disjoint_image (disjoint_embRow ctrl hk) c₁ c₂ hab
    have hcs_w : ∀ a₁ a₂ b₁ b₂, embRow ctrl a₁ b₁ ≠ embRow str a₂ b₂ := fun a₁ a₂ b₁ b₂ ↦
      ne_of_disjoint_image (Disjoint.mono (image_embRow_subset ctrl a₁)
        (image_embRow_subset str a₂) hcs) b₁ b₂
    have hk_ne_fk : k₁ ≠ f k₂ := fun h ↦ by
      have hf1 : f k₁ = k₂ := by rw [h, hf k₂]
      omega
    have hfk_ne_k : f k₁ ≠ k₂ := fun h ↦ by
      have hf2 : f k₂ = k₁ := by rw [← h, hf k₁]
      omega
    have hfk_ne_fk : c₁ = c₂ → f k₁ ≠ f k₂ := fun hc h ↦ by
      have hk : k₁ = k₂ := by rw [← hf k₁, h, hf k₂]
      exact hne (by rw [hk, hc])
    rcases hz₁ with rfl | rfl | rfl <;> rcases hz₂ with h | h | h
    · exact hne_ctrl h
    · exact hcs_w k₁ k₂ c₁ c₂ h
    · exact hcs_w k₁ (f k₂) c₁ c₂ h
    · exact hcs_w k₂ k₁ c₂ c₁ h.symm
    · by_cases hc : c₁ = c₂
      · subst hc
        have hk : k₁ ≠ k₂ := fun hk ↦ hne (by rw [hk])
        exact hne_pair k₁ k₂ c₁ c₁ (Or.inl hk) h
      · exact hne_pair k₁ k₂ c₁ c₂ (Or.inr hc) h
    · exact hne_pair k₁ (f k₂) c₁ c₂ (Or.inl hk_ne_fk) h
    · exact hcs_w k₂ (f k₁) c₂ c₁ h.symm
    · exact hne_pair (f k₁) k₂ c₁ c₂ (Or.inl hfk_ne_k) h
    · by_cases hc : c₁ = c₂
      · exact hne_pair (f k₁) (f k₂) c₁ c₂ (Or.inl (hfk_ne_fk hc)) h
      · exact hne_pair (f k₁) (f k₂) c₁ c₂ (Or.inr hc) h
  LayeredCircuit.parList gates hdisj

private theorem depth_ctrlInvolLayer_le {m n w : ℕ} (f : Fin n → Fin n)
    (hf : ∀ k, f (f k) = k) (ctrl str : Fin (n * w) ↪ Fin m)
    (hcs : Disjoint (Finset.univ.image ctrl) (Finset.univ.image str)) :
    (ctrlInvolLayer f hf ctrl str hcs).depth ≤ 3 := by
  unfold ctrlInvolLayer
  refine LayeredCircuit.depth_parList_le _ _ (d := 3) fun C hC ↦ ?_
  rcases List.mem_map.mp hC with ⟨⟨p, hp⟩, _, rfl⟩
  simp

private theorem wireSet_ctrlInvolLayer_subset {m n w : ℕ} (f : Fin n → Fin n)
    (hf : ∀ k, f (f k) = k) (ctrl str : Fin (n * w) ↪ Fin m)
    (hcs : Disjoint (Finset.univ.image ctrl) (Finset.univ.image str)) :
    (ctrlInvolLayer f hf ctrl str hcs).wireSet ⊆
      Finset.univ.image ctrl ∪ Finset.univ.image str := by
  intro z hz
  unfold ctrlInvolLayer at hz
  rw [LayeredCircuit.mem_wireSet_parList] at hz
  rcases hz with ⟨C, hC, hzC⟩
  rcases List.mem_map.mp hC with ⟨⟨p, hp⟩, _, rfl⟩
  rw [wireSet_fredkinGate] at hzC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzC
  rcases hzC with rfl | rfl | rfl
  · exact Finset.mem_union_left _ (image_embRow_subset ctrl p.1
      (Finset.mem_image_of_mem _ (Finset.mem_univ p.2)))
  · exact Finset.mem_union_right _ (image_embRow_subset str p.1
      (Finset.mem_image_of_mem _ (Finset.mem_univ p.2)))
  · exact Finset.mem_union_right _ (image_embRow_subset str (f p.1)
      (Finset.mem_image_of_mem _ (Finset.mem_univ p.2)))

private theorem eval_ctrlInvolLayer_ket {m n w : ℕ} (f : Fin n → Fin n)
    (hf : ∀ k, f (f k) = k) (ctrl str : Fin (n * w) ↪ Fin m)
    (hcs : Disjoint (Finset.univ.image ctrl) (Finset.univ.image str))
    (x : Fin m → Bool) (b : Bool)
    (hctrl : ∀ (k : Fin n) (c : Fin w), x (embRow ctrl k c) = b) :
    ∃ y : Fin m → Bool,
      (ctrlInvolLayer f hf ctrl str hcs).eval (ket x) = ket y ∧
      (∀ j, j ∉ Finset.univ.image str → y j = x j) ∧
      (∀ (k : Fin n) (c : Fin w),
        y (embRow str k c) = if b then x (embRow str (f k) c) else x (embRow str k c)) := by
  classical
  let gateOf : { p : Fin n × Fin w // p ∈ involPairs n w f } → LayeredCircuit m :=
    fun ⟨p, hp⟩ ↦
      have hlt : p.1.val < (f p.1).val := mem_involPairs.mp hp
      have hne : p.1 ≠ f p.1 := fun h ↦ by rw [← h] at hlt; omega
      fredkinGate (embRow ctrl p.1 p.2) (embRow str p.1 p.2) (embRow str (f p.1) p.2)
        (ne_of_disjoint_image (Disjoint.mono (image_embRow_subset ctrl p.1)
          (image_embRow_subset str p.1) hcs) p.2 p.2)
        (ne_of_disjoint_image (Disjoint.mono (image_embRow_subset ctrl p.1)
          (image_embRow_subset str (f p.1)) hcs) p.2 p.2)
        (ne_of_disjoint_image (disjoint_embRow str hne) p.2 p.2)
  have hseq : ∀ (l : List { p : Fin n × Fin w // p ∈ involPairs n w f }),
      (l.map Subtype.val).Nodup →
      ∀ (z : Fin m → Bool),
        (∀ (k : Fin n) (c : Fin w), z (embRow ctrl k c) = b) →
        ∃ y : Fin m → Bool,
          (LayeredCircuit.seqList (l.map gateOf)).eval (ket z) = ket y ∧
          (∀ j, j ∉ Finset.univ.image str → y j = z j) ∧
          (∀ (k : Fin n) (c : Fin w),
            y (embRow str k c) =
              if b ∧ ((k, c) ∈ l.map Subtype.val ∨ (f k, c) ∈ l.map Subtype.val) then
                z (embRow str (f k) c)
              else z (embRow str k c)) := by
    intro l
    induction l with
    | nil =>
      intro _ z _
      refine ⟨z, by simp, fun _ _ ↦ rfl, fun k c ↦ by simp⟩
    | cons p l ih =>
      intro hnd z hz_ctrl
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases p with ⟨⟨k₀, c₀⟩, hp₀⟩
      have hlt₀ : k₀.val < (f k₀).val := mem_involPairs.mp hp₀
      have hne₀ : k₀ ≠ f k₀ := fun h ↦ by rw [← h] at hlt₀; omega
      set u := embRow str k₀ c₀
      set v := embRow str (f k₀) c₀
      set z' := if z (embRow ctrl k₀ c₀) then
        Function.update (Function.update z u (z v)) v (z u) else z
      have hz'_ctrl : ∀ (k : Fin n) (c : Fin w), z' (embRow ctrl k c) = b := fun k c ↦ by
        have h1 : embRow ctrl k c ≠ u := ne_of_disjoint_image (Disjoint.mono
          (image_embRow_subset ctrl k) (image_embRow_subset str k₀) hcs) c c₀
        have h2 : embRow ctrl k c ≠ v := ne_of_disjoint_image (Disjoint.mono
          (image_embRow_subset ctrl k) (image_embRow_subset str (f k₀)) hcs) c c₀
        simp only [z', hz_ctrl k₀ c₀]
        cases b <;> simp [Function.update_of_ne h1, Function.update_of_ne h2, hz_ctrl k c]
      obtain ⟨y, hy_eval, hy_off, hy_str⟩ := ih hnd.2 z' hz'_ctrl
      refine ⟨y, ?_, ?_, ?_⟩
      · simp only [List.map_cons, LayeredCircuit.seqList_cons, LayeredCircuit.eval_seq, gateOf,
          eval_fredkinGate_ket]
        exact hy_eval
      · intro j hj
        rw [hy_off j hj]
        have h1 : j ≠ u := fun h ↦ hj (h ▸ image_embRow_subset str k₀
          (Finset.mem_image_of_mem _ (Finset.mem_univ c₀)))
        have h2 : j ≠ v := fun h ↦ hj (h ▸ image_embRow_subset str (f k₀)
          (Finset.mem_image_of_mem _ (Finset.mem_univ c₀)))
        simp only [z']
        cases z (embRow ctrl k₀ c₀) <;> simp [Function.update_of_ne h1, Function.update_of_ne h2]
      · intro k c
        rw [hy_str k c]
        have hpair_disj : ∀ (k' : Fin n) (c' : Fin w), (k', c') ∈ l.map Subtype.val →
            k' ≠ f k₀ ∧ f k' ≠ k₀ ∧ (c' = c₀ → k' ≠ k₀ ∧ f k' ≠ f k₀) := by
          intro k' c' hm
          rcases List.mem_map.mp hm with ⟨⟨⟨ka, ca⟩, hpa⟩, hmem, hEq⟩
          injection hEq with hk' hc'
          subst hk'; subst hc'
          have hlta : ka.val < (f ka).val := mem_involPairs.mp hpa
          refine ⟨fun h ↦ by
              have hval : (f ka).val = k₀.val := congrArg Fin.val (by rw [h, hf])
              have hval2 : ka.val = (f k₀).val := congrArg Fin.val h
              omega,
            fun h ↦ by
              have hval : (f k₀).val = ka.val := congrArg Fin.val (by rw [← h, hf])
              have hval2 : (f ka).val = k₀.val := congrArg Fin.val h
              omega,
            fun hc ↦ ⟨fun hk ↦ hnd.1 (hk ▸ hc ▸ hm),
              fun hfk ↦ hnd.1 (by
                have hk : ka = k₀ := by rw [← hf ka, hfk, hf k₀]
                exact hk ▸ hc ▸ hm)⟩⟩
        have huv_ne : u ≠ v := ne_of_disjoint_image (disjoint_embRow str hne₀) c₀ c₀
        have hz'_str : ∀ (a : Fin n) (d : Fin w),
            z' (embRow str a d) =
              if b ∧ ((a, d) = (k₀, c₀) ∨ (f a, d) = (k₀, c₀)) then
                z (embRow str (f a) d)
              else z (embRow str a d) := by
          intro a d
          simp only [z', hz_ctrl k₀ c₀]
          by_cases hb : b = true
          · subst hb
            by_cases ha1 : a = k₀ ∧ d = c₀
            · rcases ha1 with ⟨rfl, rfl⟩
              simp [u, v, Function.update_of_ne huv_ne]
            · by_cases ha2 : f a = k₀ ∧ d = c₀
              · rcases ha2 with ⟨hfa, rfl⟩
                have ha_eq : a = f k₀ := by rw [← hfa, hf a]
                subst ha_eq
                have hf_fk : f (f k₀) = k₀ := hf k₀
                simp [u, v, hf_fk]
              · have hne_u : embRow str a d ≠ u := fun h ↦ by
                  by_cases hak : a = k₀
                  · subst hak; exact ha1 ⟨rfl, (embRow str a).injective h⟩
                  · exact ne_of_disjoint_image (disjoint_embRow str hak) d c₀ h
                have hne_v : embRow str a d ≠ v := fun h ↦ by
                  by_cases haf : a = f k₀
                  · subst haf; exact ha2 ⟨hf k₀, (embRow str (f k₀)).injective h⟩
                  · exact ne_of_disjoint_image (disjoint_embRow str haf) d c₀ h
                have hnot1 : (a, d) ≠ (k₀, c₀) := fun h ↦ ha1 (Prod.mk.inj h)
                have hnot2 : (f a, d) ≠ (k₀, c₀) := fun h ↦ ha2 (Prod.mk.inj h)
                simp [hne_u, hne_v, hnot1, hnot2]
          · simp [Bool.eq_false_iff.mpr hb]
        rw [hz'_str k c, hz'_str (f k) c]
        by_cases hb : b = true
        · subst hb
          by_cases hmem : (k, c) ∈ l.map Subtype.val ∨ (f k, c) ∈ l.map Subtype.val
          · have hnot0 : ¬((f k, c) = (k₀, c₀) ∨ (f (f k), c) = (k₀, c₀)) := by
              rw [hf k]
              rintro (h1 | h2)
              · rcases Prod.mk.inj h1 with ⟨hfk, rfl⟩
                rcases hmem with hm | hm
                · exact (hpair_disj k c hm).2.1 hfk
                · exact ((hpair_disj (f k) c hm).2.2 rfl).1 hfk
              · rcases Prod.mk.inj h2 with ⟨hk, rfl⟩
                rcases hmem with hm | hm
                · exact ((hpair_disj k c hm).2.2 rfl).1 hk
                · exact (hpair_disj (f k) c hm).1 (by rw [hk])
            have hcons : (k, c) ∈ (k₀, c₀) :: l.map Subtype.val ∨
                (f k, c) ∈ (k₀, c₀) :: l.map Subtype.val :=
              hmem.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
            simp only [List.map_cons, true_and, eq_true hmem, eq_false hnot0, eq_true hcons,
              ↓reduceIte]
          · have hcons_iff : ((k, c) ∈ (k₀, c₀) :: l.map Subtype.val ∨
                (f k, c) ∈ (k₀, c₀) :: l.map Subtype.val) ↔
                ((k, c) = (k₀, c₀) ∨ (f k, c) = (k₀, c₀)) := by
              simp only [List.mem_cons]
              constructor
              · rintro ((h | h) | (h | h))
                · exact Or.inl h
                · exact absurd (Or.inl h) hmem
                · exact Or.inr h
                · exact absurd (Or.inr h) hmem
              · rintro (h | h)
                · exact Or.inl (Or.inl h)
                · exact Or.inr (Or.inl h)
            simp only [List.map_cons, true_and, eq_false hmem, hcons_iff, ↓reduceIte]
        · simp [Bool.eq_false_iff.mpr hb]
  unfold ctrlInvolLayer
  rw [LayeredCircuit.eval_parList]
  have hnd : ((involPairs n w f).attach.map Subtype.val).Nodup := by
    rw [List.attach_map_subtype_val]; exact nodup_involPairs n w f
  obtain ⟨y, hy_eval, hy_off, hy_str⟩ := hseq (involPairs n w f).attach hnd x hctrl
  refine ⟨y, hy_eval, hy_off, fun k c ↦ ?_⟩
  rw [hy_str k c, List.attach_map_subtype_val]
  by_cases hb : b = true
  · subst hb
    by_cases hlt : k.val < (f k).val
    · have hm : (k, c) ∈ involPairs n w f := mem_involPairs.mpr hlt
      simp [hm]
    · by_cases hgt : (f k).val < k.val
      · have hm : (f k, c) ∈ involPairs n w f := mem_involPairs.mpr (by rw [hf k]; exact hgt)
        simp [hm]
      · have heq : f k = k := Fin.ext (by omega)
        simp [heq]
  · simp [Bool.eq_false_iff.mpr hb]

/-! ### Controlled Circular Shift `ROT` (`main.tex:346-360`, Table 2) -/

/-- One binary stage of `ROT`: controlled on qubit `ctrlBit`, cyclically shifts `str` rightward
by `s` positions using `2^p * w` clean ancillas (`depth ≤ 2 ⌈log₂(nw+1)⌉ + 6`). -/
private noncomputable def rotStage {m p w : ℕ} (s : ℕ) (ctrlBit : Fin m)
    (str anc : Fin (2 ^ p * w) ↪ Fin m)
    (hcs : ctrlBit ∉ Finset.univ.image str)
    (hca : ctrlBit ∉ Finset.univ.image anc)
    (hsa : Disjoint (Finset.univ.image str) (Finset.univ.image anc)) : LayeredCircuit m :=
  let fan := fanoutTree (2 ^ p * w + 1) (embCons ctrlBit anc hca)
  let l1 := ctrlInvolLayer (invZero (2 ^ p) (by positivity))
    (invZero_invZero (2 ^ p) (by positivity)) anc str hsa.symm
  let l2 := ctrlInvolLayer (invShift (2 ^ p) (by positivity) s)
    (invShift_invShift (2 ^ p) (by positivity) s) anc str hsa.symm
  let _ := hcs
  LayeredCircuit.seq fan (LayeredCircuit.seq l1 (LayeredCircuit.seq l2 fan.inv))

private theorem depth_rotStage_le {m p w : ℕ} (s : ℕ) (ctrlBit : Fin m)
    (str anc : Fin (2 ^ p * w) ↪ Fin m)
    (hcs : ctrlBit ∉ Finset.univ.image str)
    (hca : ctrlBit ∉ Finset.univ.image anc)
    (hsa : Disjoint (Finset.univ.image str) (Finset.univ.image anc)) :
    (rotStage s ctrlBit str anc hcs hca hsa).depth ≤
      2 * Nat.clog 2 (2 ^ p * w + 1) + 6 := by
  simp only [rotStage, LayeredCircuit.depth_seq, LayeredCircuit.depth_inv]
  have hfan := depth_fanoutTree_le (2 ^ p * w + 1) (embCons ctrlBit anc hca)
  have hl1 := depth_ctrlInvolLayer_le (invZero (2 ^ p) (by positivity))
    (invZero_invZero (2 ^ p) (by positivity)) anc str hsa.symm
  have hl2 := depth_ctrlInvolLayer_le (invShift (2 ^ p) (by positivity) s)
    (invShift_invShift (2 ^ p) (by positivity) s) anc str hsa.symm
  omega

private theorem wireSet_rotStage_subset {m p w : ℕ} (s : ℕ) (ctrlBit : Fin m)
    (str anc : Fin (2 ^ p * w) ↪ Fin m)
    (hcs : ctrlBit ∉ Finset.univ.image str)
    (hca : ctrlBit ∉ Finset.univ.image anc)
    (hsa : Disjoint (Finset.univ.image str) (Finset.univ.image anc)) :
    (rotStage s ctrlBit str anc hcs hca hsa).wireSet ⊆
      insert ctrlBit (Finset.univ.image str ∪ Finset.univ.image anc) := by
  intro j hj
  simp only [rotStage, LayeredCircuit.wireSet_seq, LayeredCircuit.wireSet_inv,
    Finset.mem_union] at hj
  rcases hj with hf1 | (h1 | (h2 | hf2))
  · have hm := wireSet_fanoutTree_subset _ _ hf1
    rw [image_embCons, Finset.mem_insert] at hm
    rcases hm with rfl | hm
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hm)
  · have hm := wireSet_ctrlInvolLayer_subset _ _ _ _ _ h1
    rcases Finset.mem_union.mp hm with h | h
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  · have hm := wireSet_ctrlInvolLayer_subset _ _ _ _ _ h2
    rcases Finset.mem_union.mp hm with h | h
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  · have hm := wireSet_fanoutTree_subset _ _ hf2
    rw [image_embCons, Finset.mem_insert] at hm
    rcases hm with rfl | hm
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hm)

private theorem eval_rotStage_ket {m p w : ℕ} (s : ℕ) (ctrlBit : Fin m)
    (str anc : Fin (2 ^ p * w) ↪ Fin m)
    (hcs : ctrlBit ∉ Finset.univ.image str)
    (hca : ctrlBit ∉ Finset.univ.image anc)
    (hsa : Disjoint (Finset.univ.image str) (Finset.univ.image anc))
    (x : Fin m → Bool) (hclean : ∀ i : Fin (2 ^ p * w), x (anc i) = false) :
    ∃ y : Fin m → Bool,
      (rotStage s ctrlBit str anc hcs hca hsa).eval (ket x) = ket y ∧
      (∀ j, j ∉ Finset.univ.image str → y j = x j) ∧
      readStr y str = if x ctrlBit then rotRight (readStr x str) s else readStr x str := by
  let ws := embCons ctrlBit anc hca
  have hcleanW : ∀ i : Fin (2 ^ p * w + 1), i.val ≠ 0 → x (ws i) = false := by
    intro i hi
    have hws : ws i = anc ⟨i.val - 1, by omega⟩ := by simp [ws, embCons_apply, hi]
    rw [hws]; exact hclean _
  set x₁ : Fin m → Bool := fun j ↦ if ∃ i, ws i = j then x ctrlBit else x j
  have hfan1 : (fanoutTree (2 ^ p * w + 1) ws).eval (ket x) = ket x₁ := by
    have h := eval_fanoutTree_ket (2 ^ p * w + 1) (Nat.succ_pos _) ws x hcleanW
    rwa [show ws ⟨0, Nat.succ_pos _⟩ = ctrlBit from embCons_zero ctrlBit anc hca] at h
  have hx1_anc : ∀ (k : Fin (2 ^ p)) (c : Fin w), x₁ (embRow anc k c) = x ctrlBit := fun k c ↦ by
    have hmem : embRow anc k c ∈ Finset.univ.image anc :=
      image_embRow_subset anc k (Finset.mem_image_of_mem _ (Finset.mem_univ c))
    rcases Finset.mem_image.mp hmem with ⟨idx, _, hidx⟩
    have hex : ∃ i, ws i = embRow anc k c := ⟨idx.succ, by rw [embCons_succ, hidx]⟩
    simp [x₁, hex]
  have hx1_str : ∀ (k : Fin (2 ^ p)) (c : Fin w), x₁ (embRow str k c) = x (embRow str k c) :=
    fun k c ↦ by
      have hnot : ¬∃ i, ws i = embRow str k c := by
        rintro ⟨i, hi⟩
        have hm : embRow str k c ∈ Finset.univ.image ws :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
        rw [image_embCons, Finset.mem_insert] at hm
        have hms : embRow str k c ∈ Finset.univ.image str :=
          image_embRow_subset str k (Finset.mem_image_of_mem _ (Finset.mem_univ c))
        rcases hm with h | h
        · exact hcs (h ▸ hms)
        · exact Finset.disjoint_left.mp hsa hms h
      simp [x₁, hnot]
  obtain ⟨x₂, hx2_eval, hx2_off, hx2_str⟩ := eval_ctrlInvolLayer_ket
    (invZero (2 ^ p) (by positivity)) (invZero_invZero (2 ^ p) (by positivity))
    anc str hsa.symm x₁ (x ctrlBit) hx1_anc
  have hx2_anc : ∀ (k : Fin (2 ^ p)) (c : Fin w), x₂ (embRow anc k c) = x ctrlBit := fun k c ↦ by
    have hnot : embRow anc k c ∉ Finset.univ.image str := fun hm ↦
      Finset.disjoint_left.mp hsa hm (image_embRow_subset anc k
        (Finset.mem_image_of_mem _ (Finset.mem_univ c)))
    rw [hx2_off _ hnot, hx1_anc k c]
  obtain ⟨x₃, hx3_eval, hx3_off, hx3_str⟩ := eval_ctrlInvolLayer_ket
    (invShift (2 ^ p) (by positivity) s) (invShift_invShift (2 ^ p) (by positivity) s)
    anc str hsa.symm x₂ (x ctrlBit) hx2_anc
  set y : Fin m → Bool := fun j ↦ if j ∈ Finset.univ.image str then x₃ j else x j
  have hy_fan : (fanoutTree (2 ^ p * w + 1) ws).eval (ket y) = ket x₃ := by
    have hcleanY : ∀ i : Fin (2 ^ p * w + 1), i.val ≠ 0 → y (ws i) = false := by
      intro i hi
      have hws : ws i = anc ⟨i.val - 1, by omega⟩ := by simp [ws, embCons_apply, hi]
      rw [hws]
      have hnot : anc ⟨i.val - 1, by omega⟩ ∉ Finset.univ.image str := fun hm ↦
        Finset.disjoint_left.mp hsa hm (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      simp only [y, hnot, ↓reduceIte, hclean]
    have hyc : y ctrlBit = x ctrlBit := by simp only [y, hcs, ↓reduceIte]
    rw [eval_fanoutTree_ket (2 ^ p * w + 1) (Nat.succ_pos _) ws y hcleanY]
    congr 1
    funext j
    have hws0 : ws ⟨0, Nat.succ_pos _⟩ = ctrlBit := embCons_zero ctrlBit anc hca
    rw [hws0, hyc]
    by_cases hjS : j ∈ Finset.univ.image str
    · have hnotW : ¬∃ i, ws i = j := by
        rintro ⟨i, hi⟩
        have hm : j ∈ Finset.univ.image ws := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
        rw [image_embCons, Finset.mem_insert] at hm
        rcases hm with rfl | h
        · exact hcs hjS
        · exact Finset.disjoint_left.mp hsa hjS h
      simp only [hnotW, y, hjS, ↓reduceIte]
    · rw [hx3_off j hjS, hx2_off j hjS]
      simp only [x₁, y, hjS, ↓reduceIte]
  refine ⟨y, ?_, ?_, ?_⟩
  · simp only [rotStage, LayeredCircuit.eval_seq]
    rw [hfan1, hx2_eval, hx3_eval, ← hy_fan, LayeredCircuit.eval_inv_eval]
  · intro j hj; simp only [y, hj, ↓reduceIte]
  · funext k c
    have hms : embRow str k c ∈ Finset.univ.image str :=
      image_embRow_subset str k (Finset.mem_image_of_mem _ (Finset.mem_univ c))
    simp only [readStr, y, hms, ↓reduceIte, hx3_str k c]
    cases hcb : x ctrlBit
    · simp only [hcb, Bool.false_eq_true, ↓reduceIte, hx2_str k c, hx1_str k c]; rfl
    · simp only [hcb, ↓reduceIte, hx2_str, hx1_str]
      rw [rotRight_apply, invZero_invShift (2 ^ p) (by positivity) s k]; rfl

private noncomputable def rotCircuitPrefix {m p w : ℕ} (sh : Fin p ↪ Fin m)
    (str anc : Fin (2 ^ p * w) ↪ Fin m)
    (hss : Disjoint (Finset.univ.image sh) (Finset.univ.image str))
    (hsa : Disjoint (Finset.univ.image sh) (Finset.univ.image anc))
    (hsta : Disjoint (Finset.univ.image str) (Finset.univ.image anc)) :
    (k : ℕ) → k ≤ p → LayeredCircuit m
  | 0, _ => LayeredCircuit.empty m
  | k + 1, hk =>
    have hcs : sh ⟨k, hk⟩ ∉ Finset.univ.image str := fun hm ↦
      Finset.disjoint_left.mp hss (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm
    have hca : sh ⟨k, hk⟩ ∉ Finset.univ.image anc := fun hm ↦
      Finset.disjoint_left.mp hsa (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm
    LayeredCircuit.seq (rotCircuitPrefix sh str anc hss hsa hsta k (by omega))
      (rotStage (2 ^ k) (sh ⟨k, hk⟩) str anc hcs hca hsta)

/-- **Controlled Circular Shift `ROT`** (`arXiv:2309.01250`, Section 4, `main.tex:346-360`,
Table 2): maps `|j⟩ |x⟩ |0^{nw}⟩ ↦ |j⟩ |rotRight x j⟩ |0^{nw}⟩` in depth
`≤ p * (2 ⌈log₂(2^p * w + 1)⌉ + 6) = O(log² n + log n log w)`. -/
noncomputable def rotCircuit {m p w : ℕ} (sh : Fin p ↪ Fin m)
    (str anc : Fin (2 ^ p * w) ↪ Fin m)
    (hss : Disjoint (Finset.univ.image sh) (Finset.univ.image str))
    (hsa : Disjoint (Finset.univ.image sh) (Finset.univ.image anc))
    (hsta : Disjoint (Finset.univ.image str) (Finset.univ.image anc)) : LayeredCircuit m :=
  rotCircuitPrefix sh str anc hss hsa hsta p le_rfl

theorem depth_rotCircuit_le {m p w : ℕ} (sh : Fin p ↪ Fin m)
    (str anc : Fin (2 ^ p * w) ↪ Fin m)
    (hss : Disjoint (Finset.univ.image sh) (Finset.univ.image str))
    (hsa : Disjoint (Finset.univ.image sh) (Finset.univ.image anc))
    (hsta : Disjoint (Finset.univ.image str) (Finset.univ.image anc)) :
    (rotCircuit sh str anc hss hsa hsta).depth ≤
      p * (2 * Nat.clog 2 (2 ^ p * w + 1) + 6) := by
  have hpre : ∀ (k : ℕ) (hk : k ≤ p),
      (rotCircuitPrefix sh str anc hss hsa hsta k hk).depth ≤
        k * (2 * Nat.clog 2 (2 ^ p * w + 1) + 6) := by
    intro k
    induction k with
    | zero => intro _; simp [rotCircuitPrefix]
    | succ k ih =>
      intro hk
      simp only [rotCircuitPrefix, LayeredCircuit.depth_seq]
      have h1 := ih (by omega)
      have h2 := depth_rotStage_le (2 ^ k) (sh ⟨k, hk⟩) str anc
        (fun hm ↦ Finset.disjoint_left.mp hss (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm)
        (fun hm ↦ Finset.disjoint_left.mp hsa (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm)
        hsta
      rw [Nat.succ_mul]
      omega
  exact hpre p le_rfl

theorem wireSet_rotCircuit_subset {m p w : ℕ} (sh : Fin p ↪ Fin m)
    (str anc : Fin (2 ^ p * w) ↪ Fin m)
    (hss : Disjoint (Finset.univ.image sh) (Finset.univ.image str))
    (hsa : Disjoint (Finset.univ.image sh) (Finset.univ.image anc))
    (hsta : Disjoint (Finset.univ.image str) (Finset.univ.image anc)) :
    (rotCircuit sh str anc hss hsa hsta).wireSet ⊆
      Finset.univ.image sh ∪ Finset.univ.image str ∪ Finset.univ.image anc := by
  have hpre : ∀ (k : ℕ) (hk : k ≤ p),
      (rotCircuitPrefix sh str anc hss hsa hsta k hk).wireSet ⊆
        Finset.univ.image sh ∪ Finset.univ.image str ∪ Finset.univ.image anc := by
    intro k
    induction k with
    | zero => intro _; simp [rotCircuitPrefix]
    | succ k ih =>
      intro hk j hj
      simp only [rotCircuitPrefix, LayeredCircuit.wireSet_seq, Finset.mem_union] at hj
      rcases hj with h1 | h2
      · exact ih (by omega) h1
      · have hm := wireSet_rotStage_subset (2 ^ k) (sh ⟨k, hk⟩) str anc _ _ hsta h2
        simp only [Finset.mem_insert, Finset.mem_union] at hm
        rcases hm with rfl | (h | h)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
        · exact Finset.mem_union_right _ h
  exact hpre p le_rfl

/-- Exact computational-basis action of `rotCircuit`: rotates `str` rightward by `decodeBits sh`,
restoring all ancillas and leaving every wire outside `str` unchanged. -/
theorem eval_rotCircuit_ket {m p w : ℕ} (sh : Fin p ↪ Fin m)
    (str anc : Fin (2 ^ p * w) ↪ Fin m)
    (hss : Disjoint (Finset.univ.image sh) (Finset.univ.image str))
    (hsa : Disjoint (Finset.univ.image sh) (Finset.univ.image anc))
    (hsta : Disjoint (Finset.univ.image str) (Finset.univ.image anc))
    (x : Fin m → Bool) (hclean : ∀ i : Fin (2 ^ p * w), x (anc i) = false) :
    ∃ y : Fin m → Bool,
      (rotCircuit sh str anc hss hsa hsta).eval (ket x) = ket y ∧
      (∀ j, j ∉ Finset.univ.image str → y j = x j) ∧
      readStr y str = rotRight (readStr x str) (decodeBits (x ∘ sh)) := by
  have hpre : ∀ (k : ℕ) (hk : k ≤ p),
      ∃ y : Fin m → Bool,
        (rotCircuitPrefix sh str anc hss hsa hsta k hk).eval (ket x) = ket y ∧
        (∀ j, j ∉ Finset.univ.image str → y j = x j) ∧
        readStr y str = rotRight (readStr x str) (decodeBitsPrefix (x ∘ sh) k hk) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨x, by simp [rotCircuitPrefix], fun _ _ ↦ rfl, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨y, hy_eval, hy_off, hy_rot⟩ := ih (by omega)
      have hy_clean : ∀ i : Fin (2 ^ p * w), y (anc i) = false := fun i ↦ by
        rw [hy_off _ fun hm ↦ Finset.disjoint_left.mp hsta hm
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hclean i]
      have hy_sh : y (sh ⟨k, hk⟩) = x (sh ⟨k, hk⟩) :=
        hy_off _ fun hm ↦ Finset.disjoint_left.mp hss
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm
      obtain ⟨z, hz_eval, hz_off, hz_rot⟩ := eval_rotStage_ket (2 ^ k) (sh ⟨k, hk⟩) str anc
        (fun hm ↦ Finset.disjoint_left.mp hss (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm)
        (fun hm ↦ Finset.disjoint_left.mp hsa (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm)
        hsta y hy_clean
      refine ⟨z, ?_, fun j hj ↦ (hz_off j hj).trans (hy_off j hj), ?_⟩
      · simp only [rotCircuitPrefix, LayeredCircuit.eval_seq, hy_eval, hz_eval]
      · rw [hz_rot, hy_sh, hy_rot]
        simp only [decodeBitsPrefix_succ, Function.comp_apply]
        by_cases hbit : x (sh ⟨k, hk⟩) = true
        · simp [hbit, rotRight_rotRight]
        · simp [Bool.eq_false_iff.mpr hbit]
  obtain ⟨y, h1, h2, h3⟩ := hpre p le_rfl
  rw [decodeBitsPrefix_full] at h3
  exact ⟨y, h1, h2, h3⟩

/-- Exact computational-basis action of `(rotCircuit ...).inv` (leftward rotation `ROT†`):
rotates `str` leftward by `decodeBits sh`, restoring all ancillas and external wires. -/
theorem eval_rotCircuit_inv_ket {m p w : ℕ} (sh : Fin p ↪ Fin m)
    (str anc : Fin (2 ^ p * w) ↪ Fin m)
    (hss : Disjoint (Finset.univ.image sh) (Finset.univ.image str))
    (hsa : Disjoint (Finset.univ.image sh) (Finset.univ.image anc))
    (hsta : Disjoint (Finset.univ.image str) (Finset.univ.image anc))
    (x : Fin m → Bool) (hclean : ∀ i : Fin (2 ^ p * w), x (anc i) = false) :
    ∃ y : Fin m → Bool,
      (rotCircuit sh str anc hss hsa hsta).inv.eval (ket x) = ket y ∧
      (∀ j, j ∉ Finset.univ.image str → y j = x j) ∧
      readStr y str = rotLeft (readStr x str) (decodeBits (x ∘ sh)) := by
  classical
  set y : Fin m → Bool := fun j ↦
    if h : ∃ (k : Fin (2 ^ p)) (c : Fin w), embRow str k c = j then
      rotLeft (readStr x str) (decodeBits (x ∘ sh)) h.choose h.choose_spec.choose
    else x j
  have hy_off : ∀ j, j ∉ Finset.univ.image str → y j = x j := fun j hj ↦ by
    have hnot : ¬∃ (k : Fin (2 ^ p)) (c : Fin w), embRow str k c = j := by
      rwa [← mem_image_mul_iff]
    simp [y, hnot]
  have hy_str : readStr y str = rotLeft (readStr x str) (decodeBits (x ∘ sh)) := by
    funext k c
    have hex : ∃ (k' : Fin (2 ^ p)) (c' : Fin w), embRow str k' c' = embRow str k c :=
      ⟨k, c, rfl⟩
    have hkc : hex.choose = k ∧ hex.choose_spec.choose = c := by
      set k' := hex.choose
      set c' := hex.choose_spec.choose
      have heq : embRow str k' c' = embRow str k c := hex.choose_spec.choose_spec
      by_cases hk : k' = k
      · refine ⟨hk, ?_⟩
        rw [hk] at heq
        exact (embRow str k).injective heq
      · exfalso
        exact Finset.disjoint_left.mp (disjoint_embRow str hk)
          (Finset.mem_image_of_mem _ (Finset.mem_univ c'))
          (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, heq.symm⟩)
    simp only [readStr, y, hex, ↓reduceDIte]
    rw [hkc.2, hkc.1]
  have hy_clean : ∀ i : Fin (2 ^ p * w), y (anc i) = false := fun i ↦ by
    rw [hy_off _ fun hm ↦ Finset.disjoint_left.mp hsta hm
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hclean i]
  have hy_sh : y ∘ sh = x ∘ sh := by
    funext i
    exact hy_off _ fun hm ↦ Finset.disjoint_left.mp hss
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm
  obtain ⟨z, hz_eval, hz_off, hz_rot⟩ := eval_rotCircuit_ket sh str anc hss hsa hsta y hy_clean
  have hzx : z = x := by
    funext j
    by_cases hjS : j ∈ Finset.univ.image str
    · rcases (mem_image_mul_iff str j).mp hjS with ⟨k, c, rfl⟩
      have hrot : readStr z str = readStr x str := by
        rw [hz_rot, hy_str, hy_sh, rotRight_rotLeft]
      exact congrFun (congrFun hrot k) c
    · rw [hz_off j hjS, hy_off j hjS]
  subst hzx
  refine ⟨y, ?_, hy_off, hy_str⟩
  rw [← hz_eval, LayeredCircuit.eval_inv_eval]


/-- Parallel evaluation of a family of pairwise wire-disjoint classical circuits that each map
`ket` to `ket` and preserve wires outside their own disjoint region `W i`. -/
theorem eval_parList_disjoint_ket {m α : ℕ} (cs : Fin α → LayeredCircuit m)
    (hdisj : (List.ofFn cs).Pairwise (fun c₁ c₂ ↦ Disjoint c₁.wireSet c₂.wireSet))
    (W : Fin α → Finset (Fin m))
    (hW_sub : ∀ i, (cs i).wireSet ⊆ W i)
    (hW_disj : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (x : Fin m → Bool)
    (heval : ∀ i : Fin α, ∃ yᵢ : Fin m → Bool,
      (cs i).eval (ket x) = ket yᵢ ∧ (∀ j, j ∉ W i → yᵢ j = x j)) :
    ∃ y : Fin m → Bool,
      (LayeredCircuit.parList (List.ofFn cs) hdisj).eval (ket x) = ket y ∧
      (∀ j, (∀ i, j ∉ W i) → y j = x j) ∧
      (∀ i : Fin α, ∀ j ∈ W i, ∃ yᵢ, (cs i).eval (ket x) = ket yᵢ ∧ y j = yᵢ j) := by
  classical
  choose f hf_eval hf_off using heval
  have hseq : ∀ (l : List (Fin α)), l.Nodup →
      (LayeredCircuit.seqList (l.map cs)).eval (ket x) =
        ket (fun j ↦ if h : ∃ i ∈ l, j ∈ W i then f h.choose j else x j) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons i l ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, LayeredCircuit.seqList_cons, LayeredCircuit.eval_seq]
      have hdisj_il : Disjoint (cs i).wireSet (LayeredCircuit.seqList (l.map cs)).wireSet := by
        rw [Finset.disjoint_right]
        intro w hw_l hw_i
        rw [LayeredCircuit.mem_wireSet_seqList] at hw_l
        rcases hw_l with ⟨C, hC, hwC⟩
        rcases List.mem_map.mp hC with ⟨k, hk, rfl⟩
        have hik : i ≠ k := fun h ↦ hnd.1 (h ▸ hk)
        exact Finset.disjoint_left.mp (hW_disj i k hik) (hW_sub i hw_i) (hW_sub k hwC)
      rw [LayeredCircuit.eval_comm_of_disjoint hdisj_il.symm, ih hnd.2]
      set z : Fin m → Bool := fun j ↦ if h : ∃ k ∈ l, j ∈ W k then f h.choose j else x j
      have hz_agree : ∀ j ∈ (cs i).wireSet, z j = x j := fun j hj ↦ by
        have hnot : ¬∃ k ∈ l, j ∈ W k := by
          rintro ⟨k, hk, hjk⟩
          have hik : i ≠ k := fun h ↦ hnd.1 (h ▸ hk)
          exact Finset.disjoint_left.mp (hW_disj i k hik) (hW_sub i hj) hjk
        simp [z, hnot]
      have hupd_eq : ∀ (S : Finset (Fin m)),
          (∀ j ∈ S, j ∉ (cs i).wireSet) →
          ∀ (u v : Fin m → Bool),
            (∀ j ∈ S, u j = v j) → (∀ j ∉ S, u j = x j) →
            (cs i).eval (ket u) =
              ket (fun j ↦ if j ∈ S then v j else f i j) := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _ u _ _ hu
          have hux : u = x := funext fun j ↦ hu j (by simp)
          subst hux; simpa using hf_eval i
        | insert a S ha ihS =>
          intro hS u v huv hu
          have hna : a ∉ (cs i).wireSet := hS a (Finset.mem_insert_self a S)
          have hS' : ∀ j ∈ S, j ∉ (cs i).wireSet :=
            fun j hj ↦ hS j (Finset.mem_insert_of_mem hj)
          have hu' := ihS hS' (Function.update u a (x a)) v
            (fun j hj ↦ by
              have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
              rw [Function.update_of_ne hja]
              exact huv j (Finset.mem_insert_of_mem hj))
            (fun j hj ↦ by
              by_cases hja : j = a
              · subst j; simp
              · rw [Function.update_of_ne hja]; exact hu j (by simp [hja, hj]))
          have hstep := (eval_ket_update_of_notMem_wireSet hna hu' (v a)).1
          have hupd_u : Function.update (Function.update u a (x a)) a (v a) = u := by
            funext j
            by_cases hja : j = a
            · subst j; simp [huv a (Finset.mem_insert_self a S)]
            · simp [Function.update_of_ne hja]
          rw [hupd_u] at hstep
          rw [hstep]
          congr 1
          funext j
          by_cases hja : j = a
          · subst j; simp
          · simp [hja]
      let S := Finset.univ.filter fun j ↦ j ∉ (cs i).wireSet
      have hcs_z := hupd_eq S (fun j hj ↦ (Finset.mem_filter.mp hj).2) z z
        (fun _ _ ↦ rfl) (fun j hj ↦ hz_agree j (by simpa [S] using hj))
      rw [hcs_z]
      congr 1
      funext j
      by_cases hjS : j ∈ S
      · have hjnot : j ∉ (cs i).wireSet := (Finset.mem_filter.mp hjS).2
        have hfi_x : f i j = x j :=
          (eval_ket_update_of_notMem_wireSet hjnot (hf_eval i) (x j)).2
        by_cases hjl : ∃ k ∈ l, j ∈ W k
        · have hcons : ∃ k ∈ i :: l, j ∈ W k := by
            rcases hjl with ⟨k, hk, hjk⟩; exact ⟨k, List.mem_cons_of_mem _ hk, hjk⟩
          have hch : hcons.choose = hjl.choose := by
            by_contra hne
            exact Finset.disjoint_left.mp (hW_disj _ _ hne) hcons.choose_spec.2 hjl.choose_spec.2
          simp only [hjS, ↓reduceIte, z, hjl, hcons, ↓reduceDIte, hch]
        · by_cases hji : j ∈ W i
          · have hcons : ∃ k ∈ i :: l, j ∈ W k := ⟨i, List.mem_cons_self .., hji⟩
            have hch : hcons.choose = i := by
              by_contra hne
              exact Finset.disjoint_left.mp (hW_disj _ _ hne) hcons.choose_spec.2 hji
            simp only [hjS, ↓reduceIte, z, hjl, hcons, ↓reduceDIte, hch, hfi_x]
          · have hcons : ¬∃ k ∈ i :: l, j ∈ W k := by
              rintro ⟨k, hk, hjk⟩
              rcases List.mem_cons.mp hk with rfl | hk
              · exact hji hjk
              · exact hjl ⟨k, hk, hjk⟩
            simp only [hjS, ↓reduceIte, z, hjl, hcons, ↓reduceDIte]
      · have hji_w : j ∈ (cs i).wireSet := by simpa [S] using hjS
        have hji : j ∈ W i := hW_sub i hji_w
        have hcons : ∃ k ∈ i :: l, j ∈ W k := ⟨i, List.mem_cons_self .., hji⟩
        have hch : hcons.choose = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hW_disj _ _ hne) hcons.choose_spec.2 hji
        simp only [hjS, ↓reduceIte, hcons, ↓reduceDIte, hch]
  rw [LayeredCircuit.eval_parList]
  have hmap : List.ofFn cs = (List.finRange α).map cs := by rw [← List.ofFn_eq_map]
  rw [hmap]
  set y : Fin m → Bool := fun j ↦
    if h : ∃ i ∈ List.finRange α, j ∈ W i then f h.choose j else x j
  refine ⟨y, hseq (List.finRange α) (List.nodup_finRange α), ?_, ?_⟩
  · intro j hj
    have hnot : ¬∃ i ∈ List.finRange α, j ∈ W i := by rintro ⟨i, _, hi⟩; exact hj i hi
    simp only [y, hnot, ↓reduceDIte]
  · intro i j hji
    refine ⟨f i, hf_eval i, ?_⟩
    have hex : ∃ k ∈ List.finRange α, j ∈ W k := ⟨i, List.mem_finRange i, hji⟩
    have hch : hex.choose = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hW_disj _ _ hne) hex.choose_spec.2 hji
    simp only [y, hex, ↓reduceDIte, hch]


end

end Papers.arxiv_2309_01250
