import CoverageRuntime

namespace Erdos848Coverage

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem span_13_70_0 : span 169 70 0 1024 = true := by decide +kernel
private theorem span_13_70_1 : span 169 70 1024 1024 = true := by decide +kernel
private theorem span_13_70_2 : span 169 70 2048 1024 = true := by decide +kernel
private theorem span_13_70_3 : span 169 70 3072 1024 = true := by decide +kernel
private theorem span_13_70_4 : span 169 70 4096 1024 = true := by decide +kernel
private theorem span_13_70_5 : span 169 70 5120 1024 = true := by decide +kernel
private theorem span_13_70_6 : span 169 70 6144 1024 = true := by decide +kernel
private theorem span_13_70_7 : span 169 70 7168 1024 = true := by decide +kernel
private theorem span_13_70_8 : span 169 70 8192 1024 = true := by decide +kernel
private theorem span_13_70_9 : span 169 70 9216 1024 = true := by decide +kernel
private theorem span_13_70_10 : span 169 70 10240 1024 = true := by decide +kernel
private theorem span_13_70_11 : span 169 70 11264 1024 = true := by decide +kernel
private theorem span_13_70_12 : span 169 70 12288 1024 = true := by decide +kernel
private theorem span_13_70_13 : span 169 70 13312 1024 = true := by decide +kernel
private theorem span_13_70_14 : span 169 70 14336 1024 = true := by decide +kernel
private theorem span_13_70_15 : span 169 70 15360 1024 = true := by decide +kernel
private theorem span_13_70_16 : span 169 70 16384 1024 = true := by decide +kernel
private theorem span_13_70_17 : span 169 70 17408 1024 = true := by decide +kernel
private theorem span_13_70_18 : span 169 70 18432 1024 = true := by decide +kernel
private theorem span_13_70_19 : span 169 70 19456 1024 = true := by decide +kernel
private theorem span_13_70_20 : span 169 70 20480 1024 = true := by decide +kernel
private theorem span_13_70_21 : span 169 70 21504 1024 = true := by decide +kernel
private theorem span_13_70_22 : span 169 70 22528 1024 = true := by decide +kernel
private theorem span_13_70_23 : span 169 70 23552 1024 = true := by decide +kernel
private theorem span_13_70_24 : span 169 70 24576 1024 = true := by decide +kernel
private theorem span_13_70_25 : span 169 70 25600 1024 = true := by decide +kernel
private theorem span_13_70_26 : span 169 70 26624 1024 = true := by decide +kernel
private theorem span_13_70_27 : span 169 70 27648 1024 = true := by decide +kernel
private theorem span_13_70_28 : span 169 70 28672 914 = true := by decide +kernel
private theorem row_13_70 : span 169 70 0 29586 = true :=
  (join_spans (join_spans (join_spans (join_spans span_13_70_0 (join_spans span_13_70_1 span_13_70_2)) (join_spans (join_spans span_13_70_3 span_13_70_4) (join_spans span_13_70_5 span_13_70_6))) (join_spans (join_spans span_13_70_7 (join_spans span_13_70_8 span_13_70_9)) (join_spans (join_spans span_13_70_10 span_13_70_11) (join_spans span_13_70_12 span_13_70_13)))) (join_spans (join_spans (join_spans span_13_70_14 (join_spans span_13_70_15 span_13_70_16)) (join_spans (join_spans span_13_70_17 span_13_70_18) (join_spans span_13_70_19 span_13_70_20))) (join_spans (join_spans (join_spans span_13_70_21 span_13_70_22) (join_spans span_13_70_23 span_13_70_24)) (join_spans (join_spans span_13_70_25 span_13_70_26) (join_spans span_13_70_27 span_13_70_28)))))

private theorem span_13_99_0 : span 169 99 0 1024 = true := by decide +kernel
private theorem span_13_99_1 : span 169 99 1024 1024 = true := by decide +kernel
private theorem span_13_99_2 : span 169 99 2048 1024 = true := by decide +kernel
private theorem span_13_99_3 : span 169 99 3072 1024 = true := by decide +kernel
private theorem span_13_99_4 : span 169 99 4096 1024 = true := by decide +kernel
private theorem span_13_99_5 : span 169 99 5120 1024 = true := by decide +kernel
private theorem span_13_99_6 : span 169 99 6144 1024 = true := by decide +kernel
private theorem span_13_99_7 : span 169 99 7168 1024 = true := by decide +kernel
private theorem span_13_99_8 : span 169 99 8192 1024 = true := by decide +kernel
private theorem span_13_99_9 : span 169 99 9216 1024 = true := by decide +kernel
private theorem span_13_99_10 : span 169 99 10240 1024 = true := by decide +kernel
private theorem span_13_99_11 : span 169 99 11264 1024 = true := by decide +kernel
private theorem span_13_99_12 : span 169 99 12288 1024 = true := by decide +kernel
private theorem span_13_99_13 : span 169 99 13312 1024 = true := by decide +kernel
private theorem span_13_99_14 : span 169 99 14336 1024 = true := by decide +kernel
private theorem span_13_99_15 : span 169 99 15360 1024 = true := by decide +kernel
private theorem span_13_99_16 : span 169 99 16384 1024 = true := by decide +kernel
private theorem span_13_99_17 : span 169 99 17408 1024 = true := by decide +kernel
private theorem span_13_99_18 : span 169 99 18432 1024 = true := by decide +kernel
private theorem span_13_99_19 : span 169 99 19456 1024 = true := by decide +kernel
private theorem span_13_99_20 : span 169 99 20480 1024 = true := by decide +kernel
private theorem span_13_99_21 : span 169 99 21504 1024 = true := by decide +kernel
private theorem span_13_99_22 : span 169 99 22528 1024 = true := by decide +kernel
private theorem span_13_99_23 : span 169 99 23552 1024 = true := by decide +kernel
private theorem span_13_99_24 : span 169 99 24576 1024 = true := by decide +kernel
private theorem span_13_99_25 : span 169 99 25600 1024 = true := by decide +kernel
private theorem span_13_99_26 : span 169 99 26624 1024 = true := by decide +kernel
private theorem span_13_99_27 : span 169 99 27648 1024 = true := by decide +kernel
private theorem span_13_99_28 : span 169 99 28672 914 = true := by decide +kernel
private theorem row_13_99 : span 169 99 0 29586 = true :=
  (join_spans (join_spans (join_spans (join_spans span_13_99_0 (join_spans span_13_99_1 span_13_99_2)) (join_spans (join_spans span_13_99_3 span_13_99_4) (join_spans span_13_99_5 span_13_99_6))) (join_spans (join_spans span_13_99_7 (join_spans span_13_99_8 span_13_99_9)) (join_spans (join_spans span_13_99_10 span_13_99_11) (join_spans span_13_99_12 span_13_99_13)))) (join_spans (join_spans (join_spans span_13_99_14 (join_spans span_13_99_15 span_13_99_16)) (join_spans (join_spans span_13_99_17 span_13_99_18) (join_spans span_13_99_19 span_13_99_20))) (join_spans (join_spans (join_spans span_13_99_21 span_13_99_22) (join_spans span_13_99_23 span_13_99_24)) (join_spans (join_spans span_13_99_25 span_13_99_26) (join_spans span_13_99_27 span_13_99_28)))))

private theorem cert_13 : checkPair 5000000 ordinaryMark (13,70) = true := by
  change (span 169 70 0 29586 && span 169 99 0 29586) = true
  rw [row_13_70, row_13_99]
  rfl

private theorem span_17_38_0 : span 289 38 0 1024 = true := by decide +kernel
private theorem span_17_38_1 : span 289 38 1024 1024 = true := by decide +kernel
private theorem span_17_38_2 : span 289 38 2048 1024 = true := by decide +kernel
private theorem span_17_38_3 : span 289 38 3072 1024 = true := by decide +kernel
private theorem span_17_38_4 : span 289 38 4096 1024 = true := by decide +kernel
private theorem span_17_38_5 : span 289 38 5120 1024 = true := by decide +kernel
private theorem span_17_38_6 : span 289 38 6144 1024 = true := by decide +kernel
private theorem span_17_38_7 : span 289 38 7168 1024 = true := by decide +kernel
private theorem span_17_38_8 : span 289 38 8192 1024 = true := by decide +kernel
private theorem span_17_38_9 : span 289 38 9216 1024 = true := by decide +kernel
private theorem span_17_38_10 : span 289 38 10240 1024 = true := by decide +kernel
private theorem span_17_38_11 : span 289 38 11264 1024 = true := by decide +kernel
private theorem span_17_38_12 : span 289 38 12288 1024 = true := by decide +kernel
private theorem span_17_38_13 : span 289 38 13312 1024 = true := by decide +kernel
private theorem span_17_38_14 : span 289 38 14336 1024 = true := by decide +kernel
private theorem span_17_38_15 : span 289 38 15360 1024 = true := by decide +kernel
private theorem span_17_38_16 : span 289 38 16384 918 = true := by decide +kernel
private theorem row_17_38 : span 289 38 0 17302 = true :=
  (join_spans (join_spans (join_spans (join_spans span_17_38_0 span_17_38_1) (join_spans span_17_38_2 span_17_38_3)) (join_spans (join_spans span_17_38_4 span_17_38_5) (join_spans span_17_38_6 span_17_38_7))) (join_spans (join_spans (join_spans span_17_38_8 span_17_38_9) (join_spans span_17_38_10 span_17_38_11)) (join_spans (join_spans span_17_38_12 span_17_38_13) (join_spans span_17_38_14 (join_spans span_17_38_15 span_17_38_16)))))

private theorem span_17_251_0 : span 289 251 0 1024 = true := by decide +kernel
private theorem span_17_251_1 : span 289 251 1024 1024 = true := by decide +kernel
private theorem span_17_251_2 : span 289 251 2048 1024 = true := by decide +kernel
private theorem span_17_251_3 : span 289 251 3072 1024 = true := by decide +kernel
private theorem span_17_251_4 : span 289 251 4096 1024 = true := by decide +kernel
private theorem span_17_251_5 : span 289 251 5120 1024 = true := by decide +kernel
private theorem span_17_251_6 : span 289 251 6144 1024 = true := by decide +kernel
private theorem span_17_251_7 : span 289 251 7168 1024 = true := by decide +kernel
private theorem span_17_251_8 : span 289 251 8192 1024 = true := by decide +kernel
private theorem span_17_251_9 : span 289 251 9216 1024 = true := by decide +kernel
private theorem span_17_251_10 : span 289 251 10240 1024 = true := by decide +kernel
private theorem span_17_251_11 : span 289 251 11264 1024 = true := by decide +kernel
private theorem span_17_251_12 : span 289 251 12288 1024 = true := by decide +kernel
private theorem span_17_251_13 : span 289 251 13312 1024 = true := by decide +kernel
private theorem span_17_251_14 : span 289 251 14336 1024 = true := by decide +kernel
private theorem span_17_251_15 : span 289 251 15360 1024 = true := by decide +kernel
private theorem span_17_251_16 : span 289 251 16384 918 = true := by decide +kernel
private theorem row_17_251 : span 289 251 0 17302 = true :=
  (join_spans (join_spans (join_spans (join_spans span_17_251_0 span_17_251_1) (join_spans span_17_251_2 span_17_251_3)) (join_spans (join_spans span_17_251_4 span_17_251_5) (join_spans span_17_251_6 span_17_251_7))) (join_spans (join_spans (join_spans span_17_251_8 span_17_251_9) (join_spans span_17_251_10 span_17_251_11)) (join_spans (join_spans span_17_251_12 span_17_251_13) (join_spans span_17_251_14 (join_spans span_17_251_15 span_17_251_16)))))

private theorem cert_17 : checkPair 5000000 ordinaryMark (17,38) = true := by
  change (span 289 38 0 17302 && span 289 251 0 17302) = true
  rw [row_17_38, row_17_251]
  rfl

private theorem span_29_41_0 : span 841 41 0 1024 = true := by decide +kernel
private theorem span_29_41_1 : span 841 41 1024 1024 = true := by decide +kernel
private theorem span_29_41_2 : span 841 41 2048 1024 = true := by decide +kernel
private theorem span_29_41_3 : span 841 41 3072 1024 = true := by decide +kernel
private theorem span_29_41_4 : span 841 41 4096 1024 = true := by decide +kernel
private theorem span_29_41_5 : span 841 41 5120 826 = true := by decide +kernel
private theorem row_29_41 : span 841 41 0 5946 = true :=
  (join_spans (join_spans span_29_41_0 (join_spans span_29_41_1 span_29_41_2)) (join_spans span_29_41_3 (join_spans span_29_41_4 span_29_41_5)))

private theorem span_29_800_0 : span 841 800 0 1024 = true := by decide +kernel
private theorem span_29_800_1 : span 841 800 1024 1024 = true := by decide +kernel
private theorem span_29_800_2 : span 841 800 2048 1024 = true := by decide +kernel
private theorem span_29_800_3 : span 841 800 3072 1024 = true := by decide +kernel
private theorem span_29_800_4 : span 841 800 4096 1024 = true := by decide +kernel
private theorem span_29_800_5 : span 841 800 5120 826 = true := by decide +kernel
private theorem row_29_800 : span 841 800 0 5946 = true :=
  (join_spans (join_spans span_29_800_0 (join_spans span_29_800_1 span_29_800_2)) (join_spans span_29_800_3 (join_spans span_29_800_4 span_29_800_5)))

private theorem cert_29 : checkPair 5000000 ordinaryMark (29,41) = true := by
  change (span 841 41 0 5946 && span 841 800 0 5946) = true
  rw [row_29_41, row_29_800]
  rfl

private theorem span_37_117_0 : span 1369 117 0 1024 = true := by decide +kernel
private theorem span_37_117_1 : span 1369 117 1024 1024 = true := by decide +kernel
private theorem span_37_117_2 : span 1369 117 2048 1024 = true := by decide +kernel
private theorem span_37_117_3 : span 1369 117 3072 581 = true := by decide +kernel
private theorem row_37_117 : span 1369 117 0 3653 = true :=
  (join_spans (join_spans span_37_117_0 span_37_117_1) (join_spans span_37_117_2 span_37_117_3))

private theorem span_37_1252_0 : span 1369 1252 0 1024 = true := by decide +kernel
private theorem span_37_1252_1 : span 1369 1252 1024 1024 = true := by decide +kernel
private theorem span_37_1252_2 : span 1369 1252 2048 1024 = true := by decide +kernel
private theorem span_37_1252_3 : span 1369 1252 3072 581 = true := by decide +kernel
private theorem row_37_1252 : span 1369 1252 0 3653 = true :=
  (join_spans (join_spans span_37_1252_0 span_37_1252_1) (join_spans span_37_1252_2 span_37_1252_3))

private theorem cert_37 : checkPair 5000000 ordinaryMark (37,117) = true := by
  change (span 1369 117 0 3653 && span 1369 1252 0 3653) = true
  rw [row_37_117, row_37_1252]
  rfl

private theorem span_41_378_0 : span 1681 378 0 1024 = true := by decide +kernel
private theorem span_41_378_1 : span 1681 378 1024 1024 = true := by decide +kernel
private theorem span_41_378_2 : span 1681 378 2048 927 = true := by decide +kernel
private theorem row_41_378 : span 1681 378 0 2975 = true :=
  (join_spans span_41_378_0 (join_spans span_41_378_1 span_41_378_2))

private theorem span_41_1303_0 : span 1681 1303 0 1024 = true := by decide +kernel
private theorem span_41_1303_1 : span 1681 1303 1024 1024 = true := by decide +kernel
private theorem span_41_1303_2 : span 1681 1303 2048 927 = true := by decide +kernel
private theorem row_41_1303 : span 1681 1303 0 2975 = true :=
  (join_spans span_41_1303_0 (join_spans span_41_1303_1 span_41_1303_2))

private theorem cert_41 : checkPair 5000000 ordinaryMark (41,378) = true := by
  change (span 1681 378 0 2975 && span 1681 1303 0 2975) = true
  rw [row_41_378, row_41_1303]
  rfl

private theorem span_53_500_0 : span 2809 500 0 1024 = true := by decide +kernel
private theorem span_53_500_1 : span 2809 500 1024 756 = true := by decide +kernel
private theorem row_53_500 : span 2809 500 0 1780 = true :=
  (join_spans span_53_500_0 span_53_500_1)

private theorem span_53_2309_0 : span 2809 2309 0 1024 = true := by decide +kernel
private theorem span_53_2309_1 : span 2809 2309 1024 756 = true := by decide +kernel
private theorem row_53_2309 : span 2809 2309 0 1780 = true :=
  (join_spans span_53_2309_0 span_53_2309_1)

private theorem cert_53 : checkPair 5000000 ordinaryMark (53,500) = true := by
  change (span 2809 500 0 1780 && span 2809 2309 0 1780) = true
  rw [row_53_500, row_53_2309]
  rfl

private theorem span_61_682_0 : span 3721 682 0 1024 = true := by decide +kernel
private theorem span_61_682_1 : span 3721 682 1024 320 = true := by decide +kernel
private theorem row_61_682 : span 3721 682 0 1344 = true :=
  (join_spans span_61_682_0 span_61_682_1)

private theorem span_61_3039_0 : span 3721 3039 0 1024 = true := by decide +kernel
private theorem span_61_3039_1 : span 3721 3039 1024 320 = true := by decide +kernel
private theorem row_61_3039 : span 3721 3039 0 1344 = true :=
  (join_spans span_61_3039_0 span_61_3039_1)

private theorem cert_61 : checkPair 5000000 ordinaryMark (61,682) = true := by
  change (span 3721 682 0 1344 && span 3721 3039 0 1344) = true
  rw [row_61_682, row_61_3039]
  rfl

private theorem span_73_776_0 : span 5329 776 0 939 = true := by decide +kernel
private theorem row_73_776 : span 5329 776 0 939 = true :=
  span_73_776_0

private theorem span_73_4553_0 : span 5329 4553 0 939 = true := by decide +kernel
private theorem row_73_4553 : span 5329 4553 0 939 = true :=
  span_73_4553_0

private theorem cert_73 : checkPair 5000000 ordinaryMark (73,776) = true := by
  change (span 5329 776 0 939 && span 5329 4553 0 939) = true
  rw [row_73_776, row_73_4553]
  rfl

private theorem span_89_3861_0 : span 7921 3861 0 632 = true := by decide +kernel
private theorem row_89_3861 : span 7921 3861 0 632 = true :=
  span_89_3861_0

private theorem span_89_4060_0 : span 7921 4060 0 632 = true := by decide +kernel
private theorem row_89_4060 : span 7921 4060 0 632 = true :=
  span_89_4060_0

private theorem cert_89 : checkPair 5000000 ordinaryMark (89,3861) = true := by
  change (span 7921 3861 0 632 && span 7921 4060 0 632) = true
  rw [row_89_3861, row_89_4060]
  rfl

private theorem span_97_4052_0 : span 9409 4052 0 532 = true := by decide +kernel
private theorem row_97_4052 : span 9409 4052 0 532 = true :=
  span_97_4052_0

private theorem span_97_5357_0 : span 9409 5357 0 532 = true := by decide +kernel
private theorem row_97_5357 : span 9409 5357 0 532 = true :=
  span_97_5357_0

private theorem cert_97 : checkPair 5000000 ordinaryMark (97,4052) = true := by
  change (span 9409 4052 0 532 && span 9409 5357 0 532) = true
  rw [row_97_4052, row_97_5357]
  rfl

private theorem span_101_515_0 : span 10201 515 0 491 = true := by decide +kernel
private theorem row_101_515 : span 10201 515 0 491 = true :=
  span_101_515_0

private theorem span_101_9686_0 : span 10201 9686 0 491 = true := by decide +kernel
private theorem row_101_9686 : span 10201 9686 0 491 = true :=
  span_101_9686_0

private theorem cert_101 : checkPair 5000000 ordinaryMark (101,515) = true := by
  change (span 10201 515 0 491 && span 10201 9686 0 491) = true
  rw [row_101_515, row_101_9686]
  rfl

private theorem span_109_5744_0 : span 11881 5744 0 421 = true := by decide +kernel
private theorem row_109_5744 : span 11881 5744 0 421 = true :=
  span_109_5744_0

private theorem span_109_6137_0 : span 11881 6137 0 421 = true := by decide +kernel
private theorem row_109_6137 : span 11881 6137 0 421 = true :=
  span_109_6137_0

private theorem cert_109 : checkPair 5000000 ordinaryMark (109,5744) = true := by
  change (span 11881 5744 0 421 && span 11881 6137 0 421) = true
  rw [row_109_5744, row_109_6137]
  rfl

private theorem span_113_1710_0 : span 12769 1710 0 392 = true := by decide +kernel
private theorem row_113_1710 : span 12769 1710 0 392 = true :=
  span_113_1710_0

private theorem span_113_11059_0 : span 12769 11059 0 392 = true := by decide +kernel
private theorem row_113_11059 : span 12769 11059 0 392 = true :=
  span_113_11059_0

private theorem cert_113 : checkPair 5000000 ordinaryMark (113,1710) = true := by
  change (span 12769 1710 0 392 && span 12769 11059 0 392) = true
  rw [row_113_1710, row_113_11059]
  rfl

private theorem span_137_6613_0 : span 18769 6613 0 267 = true := by decide +kernel
private theorem row_137_6613 : span 18769 6613 0 267 = true :=
  span_137_6613_0

private theorem span_137_12156_0 : span 18769 12156 0 267 = true := by decide +kernel
private theorem row_137_12156 : span 18769 12156 0 267 = true :=
  span_137_12156_0

private theorem cert_137 : checkPair 5000000 ordinaryMark (137,6613) = true := by
  change (span 18769 6613 0 267 && span 18769 12156 0 267) = true
  rw [row_137_6613, row_137_12156]
  rfl

def hotPairs : List (Nat × Nat) := [(13,70),(17,38),(29,41),(37,117),(41,378),(53,500),(61,682),(73,776),(89,3861),(97,4052),(101,515),(109,5744),(113,1710),(137,6613)]

theorem hot_pairs_checked : hotPairs.all (checkPair 5000000 ordinaryMark) = true := by
  simp only [hotPairs, List.all_cons, List.all_nil, cert_13,cert_17,cert_29,cert_37,cert_41,cert_53,cert_61,cert_73,cert_89,cert_97,cert_101,cert_109,cert_113,cert_137, Bool.and_self]

end Erdos848Coverage
