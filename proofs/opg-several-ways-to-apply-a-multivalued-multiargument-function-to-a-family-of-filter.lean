import OMAStatements.S_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter

-- Problem: Several ways to apply a (multivalued) multiargument function to a family of filters
-- Credit: @guiwi
-- Item 1 vs 2: infinitely many copies of the principal filter on {true}. Items 1, 2 vs 3: two copies
-- of a free ultrafilter on the naturals, where both x0 < x1 and its complement lie in up^FCD.

open OMA.S_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter
open Filter Set

namespace PortonSeveralWaysProof

/-- The identity relation. -/
def diag (α : Type) : Set (α × α) := {p | p.2 = p.1}

lemma image_diag {α : Type} (X : Set α) :
    OMA.S_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter.image
      (diag α) X = X := by
  ext b
  change (∃ a ∈ X, (a, b) ∈ diag α) ↔ b ∈ X
  simp [diag]

lemma le_apply_diag {α : Type} {G 𝒜 : Filter α} (h : G ≤ 𝒜) : G ≤ apply (diag α) 𝒜 := by
  unfold apply
  refine le_iInf₂ fun X hX => ?_
  rw [image_diag, le_principal_iff]
  exact h hX

lemma apply_diag_le {α : Type} {𝒜 : Filter α} {X : Set α} (hX : X ∈ 𝒜) :
    apply (diag α) 𝒜 ≤ 𝓟 X := by
  unfold apply
  exact (iInf₂_le X hX).trans (by rw [image_diag])

lemma mem_reloidalProduct {ι : Type} {Z : ι → Type} {𝒳 : ∀ i, Filter (Z i)}
    {X : ∀ i, Set (Z i)} (hX : ∀ i, X i ∈ 𝒳 i) : Set.pi univ X ∈ reloidalProduct 𝒳 :=
  mem_iInf_of_mem X (mem_iInf_of_mem hX (mem_principal_self _))

lemma le_starredReloidalProduct {ι : Type} {Z : ι → Type} {𝒳 : ∀ i, Filter (Z i)}
    {G : Filter (∀ i, Z i)}
    (h : ∀ (m : Finset ι) (A : ∀ i, Set (Z i)), (∀ i ∈ m, A i ∈ 𝒳 i) → Set.pi (↑m) A ∈ G) :
    G ≤ starredReloidalProduct 𝒳 :=
  le_iInf fun m => le_iInf fun A => le_iInf fun hA => le_principal_iff.2 (h m A hA)

lemma le_reloidalProduct {ι : Type} {Z : ι → Type} {𝒳 : ∀ i, Filter (Z i)}
    {G : Filter (∀ i, Z i)}
    (h : ∀ X : ∀ i, Set (Z i), (∀ i, X i ∈ 𝒳 i) → Set.pi univ X ∈ G) :
    G ≤ reloidalProduct 𝒳 :=
  le_iInf fun X => le_iInf fun hX => le_principal_iff.2 (h X hX)

/-! ### Items 1 and 2 differ: infinitely many copies of the principal filter on `{true}` -/

/-- The sequence that is `true` below `N` and `false` from `N` on. -/
def seqBelow (N : ℕ) : ℕ → Bool := fun i => decide (i < N)

lemma item1_ne_item2 :
    item1 (B := ℕ → Bool) (fun _ : ℕ => 𝓟 ({true} : Set Bool)) (diag _) ≠
      item2 (fun _ : ℕ => 𝓟 ({true} : Set Bool)) (diag _) := by
  intro h
  set S : Set (ℕ → Bool) := Set.pi univ (fun _ => ({true} : Set Bool))
  have h1 : item1 (B := ℕ → Bool) (fun _ : ℕ => 𝓟 ({true} : Set Bool)) (diag _) ≤ 𝓟 S :=
    apply_diag_le (mem_reloidalProduct fun _ => mem_principal_self _)
  have h2 : map seqBelow atTop ≤ item2 (fun _ : ℕ => 𝓟 ({true} : Set Bool)) (diag _) := by
    refine le_apply_diag (le_starredReloidalProduct fun m A hA => ?_)
    rw [mem_map]
    refine eventually_atTop.2 ⟨m.sup id + 1, fun N hN i hi => ?_⟩
    have hle : i ≤ m.sup id := Finset.le_sup (f := id) hi
    have hA' := mem_principal.1 (hA i hi)
    apply hA'
    simp only [seqBelow, mem_singleton_iff, decide_eq_true_eq]
    omega
  have hS : S ∈ map seqBelow atTop := le_principal_iff.1 (h2.trans (h ▸ h1))
  obtain ⟨N, hN⟩ := (show ∀ᶠ N in atTop, seqBelow N ∈ S from hS).exists
  have := hN N (mem_univ _)
  simp [seqBelow] at this

/-! ### Item 3 differs from items 1 and 2: two copies of a free ultrafilter on `ℕ` -/

/-- Two copies of the hyperfilter on `ℕ`. -/
noncomputable def U2 : Fin 2 → Filter ℕ := fun _ => (hyperfilter ℕ : Filter ℕ)

lemma mem_of_not_disjoint {L : Filter ℕ} {K : Set ℕ} (hL : ¬ Disjoint L (hyperfilter ℕ : Filter ℕ))
    (hK : K ∈ L) : K ∈ (hyperfilter ℕ : Filter ℕ) := by
  by_contra hc
  exact hL (disjoint_of_disjoint_of_mem disjoint_compl_right hK
    (Ultrafilter.compl_mem_iff_notMem.2 hc))

lemma infinite_of_mem {K : Set ℕ} (hK : K ∈ (hyperfilter ℕ : Filter ℕ)) : K.Infinite :=
  fun hf => notMem_hyperfilter_of_finite hf hK

lemma pair_mem {K : Fin 2 → Set ℕ} {a b : ℕ} (ha : a ∈ K 0) (hb : b ∈ K 1) :
    (![a, b] : Fin 2 → ℕ) ∈ Set.pi univ K := by
  intro i _
  fin_cases i
  · exact ha
  · exact hb

lemma up_lt : {x : Fin 2 → ℕ | x 0 < x 1} ∈ upStaroidalProduct U2 := by
  intro L hL K hK
  have h0 := infinite_of_mem (mem_of_not_disjoint (hL 0) (hK 0))
  have h1 := infinite_of_mem (mem_of_not_disjoint (hL 1) (hK 1))
  obtain ⟨a, ha⟩ := h0.nonempty
  obtain ⟨b, hb, hab⟩ := h1.exists_gt a
  exact ⟨![a, b], pair_mem ha hb, by simpa using hab⟩

lemma up_not_lt : {x : Fin 2 → ℕ | x 0 < x 1}ᶜ ∈ upStaroidalProduct U2 := by
  intro L hL K hK
  have h0 := infinite_of_mem (mem_of_not_disjoint (hL 0) (hK 0))
  have h1 := infinite_of_mem (mem_of_not_disjoint (hL 1) (hK 1))
  obtain ⟨b, hb⟩ := h1.nonempty
  obtain ⟨a, ha, hba⟩ := h0.exists_gt b
  exact ⟨![a, b], pair_mem ha hb, by simpa using hba.le⟩

lemma item3_eq_bot : item3 U2 (diag (Fin 2 → ℕ)) = ⊥ := by
  set P : Set (Fin 2 → ℕ) := {x | x 0 < x 1}
  have hP : item3 U2 (diag (Fin 2 → ℕ)) ≤ 𝓟 P := by
    unfold item3; exact (iInf₂_le P up_lt).trans (by rw [image_diag])
  have hQ : item3 U2 (diag (Fin 2 → ℕ)) ≤ 𝓟 Pᶜ := by
    unfold item3; exact (iInf₂_le Pᶜ up_not_lt).trans (by rw [image_diag])
  have := le_inf hP hQ
  rwa [inf_principal, inter_compl_self, principal_empty, le_bot_iff] at this

/-- The constant pairs `(n, n)`. -/
def constPair (n : ℕ) : Fin 2 → ℕ := fun _ => n

lemma map_le_item1 : map constPair (hyperfilter ℕ : Filter ℕ) ≤ item1 U2 (diag (Fin 2 → ℕ)) := by
  refine le_apply_diag (le_reloidalProduct fun X hX => ?_)
  rw [mem_map]
  exact mem_of_superset (iInter_mem.2 hX) fun n hn i _ => mem_iInter.1 hn i

lemma map_le_item2 : map constPair (hyperfilter ℕ : Filter ℕ) ≤ item2 U2 (diag (Fin 2 → ℕ)) := by
  refine le_apply_diag (le_starredReloidalProduct fun m A hA => ?_)
  rw [mem_map]
  exact mem_of_superset ((biInter_finset_mem m).2 hA) fun n hn i hi => mem_iInter₂.1 hn i hi

lemma map_ne_bot : map constPair (hyperfilter ℕ : Filter ℕ) ≠ ⊥ :=
  (NeBot.map inferInstance _).ne

end PortonSeveralWaysProof

open PortonSeveralWaysProof in
theorem OMA.solution : type_of% @OMA.S_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter.main := by
  refine ⟨fun h => item1_ne_item2 (h _ _ _ _ _), fun h => ?_, fun h => ?_⟩
  · have e : item1 U2 (diag _) = item3 U2 (diag _) := h _ _ _ U2 (diag _)
    have := map_le_item1
    rw [e, item3_eq_bot, le_bot_iff] at this
    exact map_ne_bot this
  · have e : item2 U2 (diag _) = item3 U2 (diag _) := h _ _ _ U2 (diag _)
    have := map_le_item2
    rw [e, item3_eq_bot, le_bot_iff] at this
    exact map_ne_bot this
