using System;

partial class Boundary
{
    // Enumerate paths obtained by removing one old site and inserting one
    // new site. The two remaining intervals can each be reversed.
    static void Exchanges(int[] p, int m)
    {
        int[] q = new int[m + 1];
        int[] contacts = new int[n];
        int[] at = new int[space];
        for (int x = 0; x < space; x++) at[x] = -1;
        for (int i = 0; i <= m; i++) at[p[i]] = i;
        for (int x = 0; x < space && !record && !saturated; x++)
        {
            if (at[x] >= 0 || ball[x] < 1 || ball[x] > 3) continue;
            int count = 0;
            for (int b = 0; b < n; b++)
            {
                int j = at[x ^ (1 << b)];
                if (j >= 0) contacts[count++] = j;
            }
            Array.Sort(contacts, 0, count);
            // Delete an endpoint. The inserted site must now attach to
            // precisely one endpoint of the remaining path.
            for (int side = 0; side < 2; side++)
            {
                int removed = side == 0 ? 0 : m;
                int left = side == 0 ? 1 : 0;
                int right = side == 0 ? m : m - 1;
                int contact = -1, keptCount = 0;
                for (int j = 0; j < count; j++)
                    if (contacts[j] != removed) { contact = contacts[j]; keptCount++; }
                if (keptCount != 1 || (contact != left && contact != right)) continue;
                bool prepend = contact == left;
                Array.Copy(p, left, q, prepend ? 1 : 0, m);
                q[prepend ? 0 : m] = x;
                Add(q, m + 1, "x" + removed + "," + x);
            }
            // Delete an interior site. The two surviving contacts must
            // lie at opposite ends of the gap, one on each component.
            for (int u = 0; u < count; u++)
            for (int v = u + 1; v < count; v++)
            {
                int l = contacts[u], r = contacts[v];
                int lo = l + 1, hi = r - 1;
                if (l != 0) hi = Math.Min(hi, l + 1);
                if (r != m) lo = Math.Max(lo, r - 1);
                if (count == 3)
                {
                    int third = contacts[3 - u - v];
                    hi = Math.Min(hi, third); lo = Math.Max(lo, third);
                }
                for (int cut = lo; cut <= hi; cut++)
                {
                    for (int j = 0; j < cut; j++)
                        q[j] = p[l == 0 ? cut - 1 - j : j];
                    q[cut] = x;
                    for (int j = cut + 1; j <= m; j++)
                        q[j] = p[r == m ? m - j + cut + 1 : j];
                    Add(q, m + 1, "x" + cut + "," + x);
                }
            }
        }
    }
}
