import Row13
namespace FM06.C13
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
def split0 : Row := ⟨139686483, 27648, 27706, 700, 9678⟩
theorem splitCheck0 : valid 134217728 split0 = true := by decide +kernel
def split1 : Row := ⟨142606336, 27706, 27737, 703, 9684⟩
theorem splitCheck1 : valid 139686483 split1 = true := by decide +kernel
end FM06.C13
