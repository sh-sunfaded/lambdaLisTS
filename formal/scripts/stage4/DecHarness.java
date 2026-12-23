import java.nio.file.*; import java.util.*;
import lists.util.Decimal;
public class DecHarness {
  static scala.math.BigInt big(String lit) {
    String s = lit.substring(0, lit.length() - 1).replace(".", "");
    return scala.math.BigInt$.MODULE$.apply(s);
  }
  public static void main(String[] a) throws Exception {
    int bad = 0, n = 0;
    for (String line : Files.readAllLines(Path.of(a[0]))) {
      String[] f = line.split("\\|");
      scala.math.BigInt x = big(f[2]), y = big(f[3]);
      scala.util.Either<String, scala.math.BigInt> r = switch (f[1]) {
        case "+" -> Decimal.add(x, y); case "-" -> Decimal.sub(x, y);
        case "*" -> Decimal.mul(x, y); default -> Decimal.div(x, y); };
      String got = r.isRight() ? "OK:" + Decimal.fmt(r.toOption().get()) : "ERR:" + r.left().toOption().get();
      n++;
      if (!got.equals(f[4])) { bad++; if (bad <= 10) System.out.println("DIFF " + line + " got " + got); }
    }
    System.out.println("cases=" + n + " diffs=" + bad);
  }
}
