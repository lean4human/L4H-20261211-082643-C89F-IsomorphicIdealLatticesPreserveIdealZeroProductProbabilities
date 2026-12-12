import Target
import IdealLatticeCertificate

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have heq := h (IdealZeroProduct.Model false) (IdealZeroProduct.Model true)
    ⟨IdealZeroProduct.orderIso⟩ 2 (by decide)
  rw [IdealZeroProduct.ideal_card _ (fun _ => IdealZeroProduct.classifyRows_sound false)
        (IdealZeroProduct.classifyRows_complete false),
      IdealZeroProduct.ideal_card _ (fun _ => IdealZeroProduct.classifyRows_sound true)
        (IdealZeroProduct.classifyRows_complete true),
      IdealZeroProduct.zero_pair_card _ (fun _ => IdealZeroProduct.classifyRows_sound false)
        (IdealZeroProduct.classifyRows_complete false),
      IdealZeroProduct.zero_pair_card _ (fun _ => IdealZeroProduct.classifyRows_sound true)
        (IdealZeroProduct.classifyRows_complete true),
      IdealZeroProduct.fieldIdealCountChunked, IdealZeroProduct.fieldIdealCountViaOrderIso,
      IdealZeroProduct.totalField, IdealZeroProduct.totalSplit] at heq
  norm_num at heq
