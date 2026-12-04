using System;
using System.Collections.Generic;
using System.IO;

// Read a closed catalogue of canonical step words. Insert valid edges from
// the highest length down, retaining a spanning forest with attaining moves.
class Components
{
    static int dim, size;
    static string[] words;
    static Dictionary<string, int> ids;
    static int[] parent, weight, ballFirst, permutation, suffixMin;
    static int[] flips, vertices, image, word, mapForward, mapReverse;
    static char[] forward, reverse;
    static StreamWriter forest;

    static string Packed(char[] chars, int count)
    {
        char[] code = new char[1 + (count + 3) / 4];
        code[0] = (char)count;
        for (int i = 0; i < count; i++)
            code[1 + i / 4] |= (char)((chars[i] - 'a') << (4 * (i % 4)));
        return new string(code);
    }

    static int Find(int id)
    {
        while (parent[id] != id)
        {
            parent[id] = parent[parent[id]];
            id = parent[id];
        }
        return id;
    }

    static void Link(int id, int other, string move)
    {
        int a = Find(id), b = Find(other);
        if (a == b) return;
        if (weight[a] < weight[b]) { int tmp = a; a = b; b = tmp; }
        parent[b] = a;
        weight[a] += weight[b];
        forest.WriteLine(id + " " + other + " " + move);
    }

    static string Key(int start, int count)
    {
        Array.Clear(mapForward, 0, dim);
        Array.Clear(mapReverse, 0, dim);
        int nextForward = 0, nextReverse = 0, comparison = 0;
        for (int i = 0; i < count; i++)
        {
            int a = word[start + i], b = word[start + count - 1 - i];
            if (mapForward[a] == 0) mapForward[a] = ++nextForward;
            if (mapReverse[b] == 0) mapReverse[b] = ++nextReverse;
            forward[i] = (char)(96 + mapForward[a]);
            reverse[i] = (char)(96 + mapReverse[b]);
            if (comparison == 0) comparison = forward[i].CompareTo(reverse[i]);
        }
        return Packed(comparison <= 0 ? forward : reverse, count);
    }

    static void ReadWord(int id)
    {
        string key = words[id];
        vertices[0] = 0;
        for (int i = 0; i < key[0]; i++)
        {
            flips[i] = (key[1 + i / 4] >> (4 * (i % 4))) & 15;
            word[i] = flips[i];
            vertices[i + 1] = vertices[i] ^ (1 << flips[i]);
        }
    }

    static int Required(string key)
    {
        int id;
        if (!ids.TryGetValue(key, out id))
            throw new InvalidDataException("Missing a required reachable shape at length " + (int)key[0]);
        return id;
    }

    static void JoinTrims(int id)
    {
        ReadWord(id);
        int m = words[id][0];
        Link(id, Required(Key(1, m - 1)), "L");
        Link(id, Required(Key(0, m - 1)), "R");
    }

    static void JoinPivots(int id)
    {
        ReadWord(id);
        int m = words[id][0];
        for (int x = 0; x < size; x++) ballFirst[x] = m + 1;
        // Backward insertion leaves the earliest index of a contacting vertex.
        for (int i = m; i >= 0; i--)
        {
            int x = vertices[i];
            ballFirst[x] = i;
            for (int bit = 0; bit < dim; bit++) ballFirst[x ^ (1 << bit)] = i;
        }
        for (int a = 0; a < dim; a++)
        for (int b = a + 1; b < dim; b++)
        {
            int mask = (1 << a) | (1 << b);
            int first = m, last = -1;
            for (int j = 0; j < m; j++)
                if (flips[j] == a || flips[j] == b)
                {
                    first = Math.Min(first, j);
                    last = j;
                }
            if (first >= last) continue;
            for (int j = 0; j <= m; j++)
            {
                int v = vertices[j];
                permutation[j] = (((v >> a) ^ (v >> b)) & 1) == 0 ? v : v ^ mask;
            }
            for (int phase = 0; phase <= 1; phase++)
            {
                int translation = phase * mask;
                suffixMin[m + 1] = m + 1;
                for (int j = m; j >= first + 1; j--)
                {
                    image[j] = permutation[j] ^ translation;
                    suffixMin[j] = Math.Min(suffixMin[j + 1], ballFirst[image[j]]);
                }
                for (int k = first + 1; k <= last; k++)
                {
                    if (image[k] != vertices[k] || ballFirst[image[k + 1]] < k ||
                        suffixMin[k + 2] <= k) continue;
                    for (int j = 0; j < m; j++)
                        word[j] = j < k ? flips[j] : flips[j] == a ? b : flips[j] == b ? a : flips[j];
                    int other = Required(Key(0, m));
                    Link(id, other, "P," + k + "," + a + "," + b);
                }
            }
        }
    }

    public static void Main(string[] args)
    {
        dim = int.Parse(args[2]);
        size = 1 << dim;
        int count = int.Parse(args[3]);
        words = new string[count];
        ids = new Dictionary<string,int>(count);
        int min = int.MaxValue, max = 0;
        var layers = new SortedDictionary<int,List<int>>();
        parent = new int[words.Length]; weight = new int[words.Length];
        int loaded = 0;
        foreach (string line in File.ReadLines(args[0]))
        {
            int id = loaded++, m = line.Length;
            words[id] = Packed(line.ToCharArray(), m);
            if (!layers.ContainsKey(m)) layers.Add(m, new List<int>());
            layers[m].Add(id);
            ids.Add(words[id], id);
            parent[id] = id; weight[id] = 1;
            min = Math.Min(min, m); max = Math.Max(max, m);
        }
        if (loaded != count) throw new InvalidDataException("Incomplete input");
        ballFirst = new int[size]; word = new int[size]; flips = new int[size];
        vertices = new int[size]; image = new int[size]; suffixMin = new int[size + 1];
        permutation = new int[size]; mapForward = new int[dim]; mapReverse = new int[dim];
        forward = new char[size]; reverse = new char[size];
        using (forest = new StreamWriter(args[1] + ".forest"))
        using (var report = new StreamWriter(args[1] + ".levels"))
        {
            for (int m = max; m >= min; m--)
            {
                if (m < max) foreach (int id in layers[m + 1]) JoinTrims(id);
                foreach (int id in layers[m]) JoinPivots(id);
                // Each line gives the component of each highest-layer record.
                report.Write(m);
                foreach (int id in layers[max]) report.Write(" " + Find(id));
                report.WriteLine();
            }
        }
    }
}
