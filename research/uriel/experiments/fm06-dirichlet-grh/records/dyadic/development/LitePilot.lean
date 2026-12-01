import Arithmetic
namespace FM06.Dyadic.Arithmetic
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
def rows100 : List Row := [(9609,13547), (9802,13577), (9997,13606), (10194,13635), (10393,13663), (10593,13691), (10796,13719), (11001,13747), (11208,13775), (11416,13802)]
theorem verify100 : walk 100 rows100 = true := by decide +kernel
end FM06.Dyadic.Arithmetic
